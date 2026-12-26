import ClassicalFPP.SpinClifford
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexEvenCliffordExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCartanClifford

noncomputable section

open CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped BigOperators

namespace ClassicalFPP.SpinClifford

/-- Restrict an even Clifford module along the complexification of the real spin group. -/
abbrev realSpinRepresentationOfClifford {J : Type*} [Fintype J] (w : J → ℝ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : CliffordAlgebra.even (QuadraticMap.weightedSumSquares ℂ (fun j ↦ (w j : ℂ)))
      →ₐ[ℂ] Module.End ℂ V) :
    Representation ℂ (spinGroup (QuadraticMap.weightedSumSquares ℝ w)) V :=
  F.toMonoidHom.comp (realSpinToComplexEvenClifford w)

variable {I : Type} [Fintype I] [LinearOrder I]

abbrev realForm (I : Type*) [Fintype I] : QuadraticForm ℝ (I → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : I ↦ (-1 : ℝ))

abbrev compactSpin (I : Type*) [Fintype I] := spinGroup (realForm I)

private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

/-- The real compact spin group spans the complex even Clifford algebra. -/
theorem compactSpin_span :
    Submodule.span ℂ (Set.range (realSpinToComplexEvenClifford (fun _ : I ↦ (-1 : ℝ)))) = ⊤ := by
  let b := Pi.basisFun ℝ I
  let B := complexCliffordOrderedEvenBasis (form I) (Pi.basisFun ℂ I) form_ortho
  apply top_unique
  rw [← B.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨s, rfl⟩
  let R := cliffordOrderedEvenBasis (realForm I) b (typeDCliffordCoordinate_ortho (-1))
  have hm : (R s).val ∈ compactSpin I := by
    rw [cliffordOrderedEvenBasis_val, cliffordOrderedBasis_apply (realForm I) b
      (typeDCliffordCoordinate_ortho (-1))]
    let e := Set.powersetCard.orderIsoOfFin (Set.powersetCard.ofCard (s := s.val) rfl)
    let l := List.ofFn fun i : Fin s.val.card ↦ b (e i)
    have heq : (l.map (CliffordAlgebra.ι (realForm I))).prod =
        (List.ofFn fun i : Fin s.val.card ↦ CliffordAlgebra.ι (realForm I) (b (e i))).prod := by
      rw [List.map_ofFn]
      rfl
    rw [← heq]
    apply vector_product_mem_spinGroup (realForm I) l
    · intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      rw [typeDCliffordCoordinate_sq]
      norm_num
    · simpa only [l, List.length_ofFn] using s.property
    · simp only [l, List.map_ofFn, Function.comp_def, b, typeDCliffordCoordinate_sq, List.prod_ofFn,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, s.property.neg_one_pow]
  refine ⟨⟨(R s).val, hm⟩, ?_⟩
  change complexifyCoordinateEvenClifford (fun _ : I ↦ (-1 : ℝ)) (R s) = B s
  exact complexifyCoordinateEvenClifford_basis (fun _ : I ↦ (-1 : ℝ))
    (typeDCliffordCoordinate_ortho (-1)) form_ortho s

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- A surjective even Clifford action is an irreducible representation of the real compact spin group. -/
theorem representation_irreducible [Nontrivial X]
    (A : CliffordAlgebra.even (form I) →ₐ[ℂ] Module.End ℂ X) (hA : Function.Surjective A) :
    Representation.IsIrreducible (realSpinRepresentationOfClifford (fun _ : I ↦ (-1 : ℝ)) A) :=
  irreducible_of_spanning_algebraAction _ A compactSpin_span hA

/-- In positive dimension the scalar minus one is an actual element of the compact spin group. -/
theorem neg_one_mem_compactSpin [Nonempty I] : (-1 : CliffordAlgebra (realForm I)) ∈ compactSpin I := by
  let i : I := Classical.arbitrary I
  let v := Pi.basisFun ℝ I i
  have h := vector_product_mem_spinGroup (realForm I) [v, v]
    (by
      intro u hu
      have hu' : u = v := by
        simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self] using hu
      subst u
      change realForm I (Pi.basisFun ℝ I i) ≠ 0
      rw [typeDCliffordCoordinate_sq]
      norm_num)
    (by norm_num) (by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      change realForm I (Pi.basisFun ℝ I i) * realForm I (Pi.basisFun ℝ I i) = 1
      rw [typeDCliffordCoordinate_sq]
      norm_num)
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    CliffordAlgebra.ι_sq_scalar, v, typeDCliffordCoordinate_sq, map_neg, map_one] using h

def centralSign [Nonempty I] : compactSpin I := ⟨-1, neg_one_mem_compactSpin⟩

/-- The nontrivial central sign acts by minus the identity in every Clifford representation. -/
theorem representation_centralSign [Nonempty I]
    (A : CliffordAlgebra.even (form I) →ₐ[ℂ] Module.End ℂ X) :
    realSpinRepresentationOfClifford (fun _ : I ↦ (-1 : ℝ)) A (centralSign (I := I)) = -1 :=
  by
    have he : realSpinToComplexEvenClifford (fun _ : I ↦ (-1 : ℝ)) centralSign = -1 := by
      apply Subtype.ext
      change complexifyCoordinateClifford (fun _ : I ↦ (-1 : ℝ)) (-1) = -1
      rw [map_neg, map_one]
    change A (realSpinToComplexEvenClifford _ centralSign) = -1
    rw [he, map_neg, map_one]

/-- The full spin space in the exterior realization. -/
abbrev standardSpace (I : Type) [Fintype I] := ExteriorAlgebra ℂ (Fin (Fintype.card I / 2) → ℂ)

private theorem form_eq_negative :
    form I = QuadraticMap.weightedSumSquares ℂ (fun _ : I ↦ (-1 : ℂ)) := by
  change QuadraticMap.weightedSumSquares ℂ (fun _ : I ↦ ((-1 : ℝ) : ℂ)) = _
  congr 1
  funext i
  norm_num

def evenCliffordEquiv (he : Even (Fintype.card I)) :
    CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ (standardSpace I) := by
  rw [form_eq_negative]
  exact negativeEvenCoordinateCliffordExteriorEquiv he

def oddCliffordEquiv (ho : Odd (Fintype.card I)) :
    CliffordAlgebra.even (form I) ≃ₐ[ℂ] Module.End ℂ (standardSpace I) := by
  rw [form_eq_negative]
  exact negativeOddCoordinateEvenCliffordExteriorEquiv ho

def oddRepresentation (ho : Odd (Fintype.card I)) : Representation ℂ (compactSpin I) (standardSpace I) :=
  realSpinRepresentationOfClifford (fun _ : I ↦ (-1 : ℝ))
    (oddCliffordEquiv ho).toAlgHom

theorem oddRepresentation_irreducible (ho : Odd (Fintype.card I)) :
    Representation.IsIrreducible (oddRepresentation (I := I) ho) :=
  representation_irreducible _ (oddCliffordEquiv ho).surjective

/-- The two volume eigenspaces carry the corresponding half-spin actions. -/
def halfRepresentation (F : CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ X) (ε : ℂ) :
    Representation ℂ (compactSpin I) (chirality F.toAlgHom ε) :=
  realSpinRepresentationOfClifford (fun _ : I ↦ (-1 : ℝ))
    (evenCliffordVolumeAction (form I) (Pi.basisFun ℂ I) form_ortho F ε)

theorem halfRepresentation_irreducible [Nonempty I]
    (F : CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ X) (he : Even (Fintype.card I))
    (ε : ℂ) (hε : ε * ε = 1) : Representation.IsIrreducible (halfRepresentation F ε) := by
  have hΩ := normalizedCoordinateCliffordVolume_sq (form I) (Pi.basisFun ℂ I) form_ortho form_coordinate
  let : Nontrivial (chirality F.toAlgHom ε) :=
    nontrivial_evenCliffordVolumeEigenspace (form I) (Pi.basisFun ℂ I) form_ortho F he hΩ ε hε
  exact representation_irreducible _
    (evenCliffordVolumeAction_surjective (form I) (Pi.basisFun ℂ I) form_ortho F he hΩ ε hε)

end ClassicalFPP.SpinClifford
