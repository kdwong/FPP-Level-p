import ClassicalFPP.SectionFiveQuaternionicNoncompactAction
import ClassicalFPP.SectionFiveQuaternionicAdjointCompatibility

/-! The tensor description of the noncompact space in the original Cartan pair. -/

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)

local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "e" => quaternionicSymplecticComplexification ε hε

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε

/-- The mixed tensor subspace is exactly the minus-one eigenspace of the
complexified Cartan involution of the original quaternionic symplectic pair. -/
theorem originalQuaternionic_noncompact_mem_iff (z : ℂ ⊗[ℝ] g₀) :
    e z ∈ quaternionicNoncompactSpace (I := Fin p) (J := Fin q) ↔
      complexificationLieEquiv (originalQuaternionicSymplecticCartanPair p q).theta z = -z := by
  rw [quaternionicNoncompactSpace, quaternionicMixedEmbedding_range]
  constructor
  · intro hz
    change complexificationLieEquiv (quaternionicSymplecticCartan ε hε) z = -z
    apply (quaternionicSymplecticComplexification ε hε).injective
    apply Subtype.ext
    change (e (complexificationLieEquiv (quaternionicSymplecticCartan ε hε) z)).val =
      (e (-z)).val
    rw [quaternionicSymplecticComplexification_theta ε hε z, map_neg]
    exact hz
  · intro hz
    change complexificationLieEquiv (quaternionicSymplecticCartan ε hε) z = -z at hz
    have he := congrArg (fun w : ℂ ⊗[ℝ] g₀ ↦ (e w).val) hz
    rw [quaternionicSymplecticComplexification_theta ε hε z, map_neg] at he
    exact he

/-- Every vector in the noncompact subspace has a unique expression in the
tensor product of the two defining symplectic representations. -/
theorem originalQuaternionic_noncompact_tensor_unique (z : ℂ ⊗[ℝ] g₀) :
    complexificationLieEquiv (originalQuaternionicSymplecticCartanPair p q).theta z = -z ↔
      ∃! t : ((Fin p ⊕ Fin p → ℂ) ⊗[ℂ] (Fin q ⊕ Fin q → ℂ)),
        e z = (quaternionicNoncompactTensorEquiv t).val := by
  constructor
  · intro hz
    let y : quaternionicNoncompactSpace (I := Fin p) (J := Fin q) :=
      ⟨e z, (originalQuaternionic_noncompact_mem_iff p q z).mpr hz⟩
    let t := (quaternionicNoncompactTensorEquiv (I := Fin p) (J := Fin q)).symm y
    refine ⟨t, ?_, ?_⟩
    · exact congrArg Subtype.val
        ((quaternionicNoncompactTensorEquiv (I := Fin p) (J := Fin q)).apply_symm_apply y).symm
    · intro s hs
      apply (quaternionicNoncompactTensorEquiv (I := Fin p) (J := Fin q)).injective
      apply Subtype.ext
      exact hs.symm.trans (congrArg Subtype.val
        ((quaternionicNoncompactTensorEquiv (I := Fin p) (J := Fin q)).apply_symm_apply y)).symm
  · rintro ⟨t, ht, _⟩
    apply (originalQuaternionic_noncompact_mem_iff p q z).mp
    rw [ht]
    exact (quaternionicNoncompactTensorEquiv t).property

/-- The original compact tangent action on the noncompact subspace is the
tensor action of the two defining symplectic representations. -/
theorem originalQuaternionic_noncompact_tensor_lie
    (Z : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q))
    (v : Fin p ⊕ Fin p → ℂ) (w : Fin q ⊕ Fin q → ℂ) :
    let A := (quaternionicCompactProductDefiningLieEquiv p q Z).1
    let B := (quaternionicCompactProductDefiningLieEquiv p q Z).2
    ⁅quaternionicCompactOriginalTangentInclusion p q Z,
      (quaternionicSymplecticComplexification ε hε).symm
        (quaternionicNoncompactTensorEquiv (v ⊗ₜ[ℂ] w)).val⁆ =
      (quaternionicSymplecticComplexification ε hε).symm (quaternionicNoncompactTensorEquiv
        (A.val.mulVec v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] B.val.mulVec w)).val := by
  intro A B
  apply (quaternionicSymplecticComplexification ε hε).injective
  change e ⁅quaternionicCompactOriginalTangentInclusion p q Z,
      (quaternionicSymplecticComplexification ε hε).symm
        (quaternionicNoncompactTensorEquiv (v ⊗ₜ[ℂ] w)).val⁆ =
    e ((quaternionicSymplecticComplexification ε hε).symm
      (quaternionicNoncompactTensorEquiv
        (A.val.mulVec v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] B.val.mulVec w)).val)
  rw [LieEquiv.map_lie, (quaternionicSymplecticComplexification ε hε).apply_symm_apply,
    (quaternionicSymplecticComplexification ε hε).apply_symm_apply]
  have hZ : e (quaternionicCompactOriginalTangentInclusion p q Z) =
      quaternionicCompactBlockLieHom (Fin p) (Fin q) (A, B) := by
    change e ((quaternionicSymplecticComplexification ε hε).symm
      (quaternionicCompactBlockLieHom (Fin p) (Fin q) (A, B))) = _
    exact (quaternionicSymplecticComplexification ε hε).apply_symm_apply _
  rw [hZ]
  exact quaternionicNoncompactTensorEquiv_lie A B v w

end ClassicalFPP.SectionFive
