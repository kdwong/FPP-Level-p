import ClassicalFPP.SpinResidualCoordinates
import ClassicalFPP.SpinResidualVolume

noncomputable section

open CliffordAlgebra Langlands.RealCoveringGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]

theorem orderedBasis_as_sorted_product (s : Finset I) :
    complexCliffordOrderedBasis (form I) (Pi.basisFun ℂ I) s =
      (s.sort.map fun i ↦ CliffordAlgebra.ι (form I) (Pi.basisFun ℂ I i)).prod := by
  rw [orderedBasis_as_product, List.ofFn_eq_map]
  change ((List.finRange s.card).map
    ((fun i ↦ CliffordAlgebra.ι (form I) (Pi.basisFun ℂ I i)) ∘ s.orderEmbOfFin rfl)).prod = _
  rw [← List.map_map, Finset.listMap_orderEmbOfFin_finRange]

private theorem sorted_complement_coordinates (i₀ : I) :
    ((Finset.univ : Finset ↥(({i₀} : Finset I)ᶜ)).sort.map Subtype.val) =
      (({i₀} : Finset I)ᶜ).sort := by
  let e : ↥(({i₀} : Finset I)ᶜ) ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hs : (Finset.univ : Finset ↥(({i₀} : Finset I)ᶜ)).map e = ({i₀} : Finset I)ᶜ := by
    ext i
    simp [e]
  have hm : StrictMonoOn e (↑(Finset.univ : Finset ↥(({i₀} : Finset I)ᶜ))) :=
    fun _ _ _ _ h ↦ h
  have hsort := hm.map_finsetSort
  rw [hs] at hsort
  have he : (e : ↥(({i₀} : Finset I)ᶜ) → I) = Subtype.val := rfl
  rw [he] at hsort
  exact hsort

/-- The full ordered coordinate word maps to the original ordered complementary word. -/
theorem residualComplexCliffordMap_orderedBasis (i₀ : I) :
    CliffordAlgebra.map (residualComplexCoordinateEmbedding i₀)
      (complexCliffordOrderedBasis (form ↥(({i₀} : Finset I)ᶜ))
        (Pi.basisFun ℂ ↥(({i₀} : Finset I)ᶜ)) Finset.univ) =
      complexCliffordOrderedBasis (form I) (Pi.basisFun ℂ I) ({i₀} : Finset I)ᶜ := by
  rw [orderedBasis_as_sorted_product, map_list_prod, List.map_map]
  change ((Finset.univ : Finset ↥(({i₀} : Finset I)ᶜ)).sort.map fun j ↦
    CliffordAlgebra.map (residualComplexCoordinateEmbedding i₀)
      (CliffordAlgebra.ι (form ↥(({i₀} : Finset I)ᶜ)) (Pi.basisFun ℂ ↥(({i₀} : Finset I)ᶜ) j))).prod = _
  simp_rw [residualComplexCliffordMap_basis]
  change (((Finset.univ : Finset ↥(({i₀} : Finset I)ᶜ)).sort.map
    ((fun i ↦ CliffordAlgebra.ι (form I) (Pi.basisFun ℂ I i)) ∘ Subtype.val)).prod) = _
  rw [← List.map_map, sorted_complement_coordinates, ← orderedBasis_as_sorted_product]

/-- The phase and induced order agree exactly, so no further orientation sign occurs. -/
theorem residualComplexCliffordMap_volume (i₀ : I) :
    CliffordAlgebra.map (residualComplexCoordinateEmbedding i₀)
      (normalizedCoordinateCliffordVolume (form ↥(({i₀} : Finset I)ᶜ))
        (Pi.basisFun ℂ ↥(({i₀} : Finset I)ᶜ))) =
      coordinateSubsetVolume ({i₀} : Finset I)ᶜ := by
  simp only [normalizedCoordinateCliffordVolume, coordinateSubsetVolume, map_smul,
    residualComplexCliffordMap_orderedBasis, Fintype.card_coe]

variable {X : Type*} [AddCommGroup X] [Module ℂ X]
  (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)

/-- The transported normalized volume is the original residual-volume operator on the original space. -/
theorem volume_residualCoordinateAction (i₀ : I) :
    volume (residualCoordinateAction F i₀) = residualVolume F i₀ := by
  change F (CliffordAlgebra.map (residualComplexCoordinateEmbedding i₀)
    (normalizedCoordinateCliffordVolume (form ↥(({i₀} : Finset I)ᶜ))
      (Pi.basisFun ℂ ↥(({i₀} : Finset I)ᶜ)))) = F (coordinateSubsetVolume ({i₀} : Finset I)ᶜ)
  rw [residualComplexCliffordMap_volume]

end ClassicalFPP.SpinClifford
