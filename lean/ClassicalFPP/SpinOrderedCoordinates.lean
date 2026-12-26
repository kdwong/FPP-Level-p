import ClassicalFPP.SpinResidualVolumeTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinVolumeLabels

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CliffordAlgebra Langlands.RealCoveringGroups

namespace ClassicalFPP.SpinClifford

variable {I J : Type} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

/-- Relabelling preserves the negative coordinate form. -/
def coordinateIsometryEquiv (e : I ≃ J) : (form I).IsometryEquiv (form J) where
  toLinearEquiv := (negativeCoordinateIsometryEquiv e).toLinearEquiv
  map_app' x := by
    change form J ((negativeCoordinateIsometryEquiv e) x) = form I x
    simpa only [form, Complex.ofReal_neg, Complex.ofReal_one] using
      (negativeCoordinateIsometryEquiv e).map_app x

theorem coordinateIsometryEquiv_basis (e : I ≃ J) (i : I) :
    coordinateIsometryEquiv e (Pi.basisFun ℂ I i) = Pi.basisFun ℂ J (e i) := by
  ext j
  change Pi.basisFun ℂ I i (e.symm j) = Pi.basisFun ℂ J (e i) j
  simp [Pi.basisFun_apply, Pi.single_apply, e.symm_apply_eq]

theorem coordinateCliffordMap_basis (e : I ≃ J) (i : I) :
    CliffordAlgebra.map (coordinateIsometryEquiv e).toIsometry
      (CliffordAlgebra.ι (form I) (Pi.basisFun ℂ I i)) =
      CliffordAlgebra.ι (form J) (Pi.basisFun ℂ J (e i)) := by
  rw [CliffordAlgebra.map_apply_ι]
  exact congrArg (CliffordAlgebra.ι (form J)) (coordinateIsometryEquiv_basis e i)

private theorem sorted_univ_map (e : I ≃o J) :
    ((Finset.univ : Finset I).sort.map e) = (Finset.univ : Finset J).sort := by
  let f := e.toEquiv.toEmbedding
  have hs : (Finset.univ : Finset I).map f = Finset.univ := by ext j; simp [f]
  have hm : StrictMonoOn f (↑(Finset.univ : Finset I)) := fun _ _ _ _ h ↦ e.strictMono h
  have hsort := hm.map_finsetSort
  rw [hs] at hsort
  exact hsort

/-- An increasing relabelling preserves normalized Clifford volume without an orientation sign. -/
theorem coordinateCliffordMap_volume (e : I ≃o J) :
    CliffordAlgebra.map (coordinateIsometryEquiv e.toEquiv).toIsometry
      (normalizedCoordinateCliffordVolume (form I) (Pi.basisFun ℂ I)) =
      normalizedCoordinateCliffordVolume (form J) (Pi.basisFun ℂ J) := by
  simp only [normalizedCoordinateCliffordVolume, map_smul, Fintype.card_congr e.toEquiv]
  congr 1
  rw [orderedBasis_as_sorted_product, map_list_prod, List.map_map]
  change ((Finset.univ : Finset I).sort.map fun i ↦
    CliffordAlgebra.map (coordinateIsometryEquiv e.toEquiv).toIsometry
      (CliffordAlgebra.ι (form I) (Pi.basisFun ℂ I i))).prod = _
  simp_rw [coordinateCliffordMap_basis]
  change ((Finset.univ : Finset I).sort.map
    ((fun j ↦ CliffordAlgebra.ι (form J) (Pi.basisFun ℂ J j)) ∘ e)).prod = _
  rw [← List.map_map, sorted_univ_map, ← orderedBasis_as_sorted_product]

/-- The same increasing relabelling acts on the even Clifford algebras. -/
def coordinateEvenCliffordEquiv (e : I ≃ J) :
    CliffordAlgebra.even (form I) ≃ₐ[ℂ] CliffordAlgebra.even (form J) :=
  evenCliffordEquivOfIsometry (coordinateIsometryEquiv e)

theorem coordinateEvenCliffordEquiv_volume (e : I ≃o J) (he : Even (Fintype.card I)) :
    coordinateEvenCliffordEquiv e.toEquiv (typeBEvenNormalizedVolume form_ortho he) =
      typeBEvenNormalizedVolume form_ortho ((Fintype.card_congr e.toEquiv) ▸ he) := by
  apply Subtype.ext
  change CliffordAlgebra.map (coordinateIsometryEquiv e.toEquiv).toIsometry
    (typeBEvenNormalizedVolume form_ortho he).val = _
  simp only [typeBEvenNormalizedVolume_val]
  exact coordinateCliffordMap_volume e

end ClassicalFPP.SpinClifford
