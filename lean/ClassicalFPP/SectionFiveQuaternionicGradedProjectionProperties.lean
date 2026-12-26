import ClassicalFPP.SectionFiveQuaternionicGradedProjection

/-! Retraction and kernel of the quaternionic graded Levi projection. -/

noncomputable section
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "h" => minusculeCartan (I := I)
variable (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε

theorem quaternionicGradedLeviProjection_left (a : I → ℝ)
    (z : quaternionicGradedLevi ε hε a) :
    quaternionicGradedLeviProjection ε hε a
      ⟨(z : ℂ ⊗[ℝ] g₀), quaternionicGradedLevi_le_parabolic ε hε a z.property⟩ = z := by
  change (gradedLeviEquiv ε hε a).symm
    (nonnegativeRootLeviProjection h (symplecticDiagonalParameter a)
      ((gradedParabolicEquiv ε hε a)
        ⟨(z : ℂ ⊗[ℝ] g₀),
          quaternionicGradedLevi_le_parabolic ε hε a z.property⟩)) = z
  have he : ((gradedParabolicEquiv ε hε a)
      ⟨(z : ℂ ⊗[ℝ] g₀),
        quaternionicGradedLevi_le_parabolic ε hε a z.property⟩) =
      ⟨((gradedLeviEquiv ε hε a) z : _),
        zeroRealRootSubalgebra_le_nonnegative h (symplecticDiagonalParameter a)
          ((gradedLeviEquiv ε hε a) z).property⟩ := by
    apply Subtype.ext
    rfl
  rw [he, nonnegativeRootLeviProjection_left]
  exact (gradedLeviEquiv ε hε a).symm_apply_apply z

theorem quaternionicGradedLeviProjection_kernel (a : I → ℝ)
    (x : quaternionicGradedParabolic ε hε a) :
    quaternionicGradedLeviProjection ε hε a x = 0 ↔
      (x : ℂ ⊗[ℝ] g₀) ∈ quaternionicGradedRadical ε hε a := by
  change (gradedLeviEquiv ε hε a).symm
      (nonnegativeRootLeviProjection h (symplecticDiagonalParameter a)
        ((gradedParabolicEquiv ε hε a) x)) = 0 ↔
      (E) (x : ℂ ⊗[ℝ] g₀) ∈
        positiveRootSubalgebra h (symplecticDiagonalParameter a)
  constructor
  · intro hx
    have hz : nonnegativeRootLeviProjection h (symplecticDiagonalParameter a)
        ((gradedParabolicEquiv ε hε a) x) = 0 := by
      apply (gradedLeviEquiv ε hε a).symm.injective
      simpa using hx
    exact (nonnegativeRootLeviProjection_kernel h
      (symplecticDiagonalParameter a) ((gradedParabolicEquiv ε hε a) x)).mp hz
  · intro hx
    have hz := (nonnegativeRootLeviProjection_kernel h
      (symplecticDiagonalParameter a) ((gradedParabolicEquiv ε hε a) x)).mpr hx
    simp [hz]

end ClassicalFPP.SectionFive
