import ClassicalFPP.SectionFiveQuaternionicResidualParabolic

/-! The residual cutoff when there are no exterior sites. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {p q : ℕ} (α : Weight p) (β : Weight q)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "h" => quaternionicFullCartan ε hε
local notation "H" => quaternionicFullCartanParameter ε hε
  (quaternionicResidualRealGradingCoordinates α β)

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification

variable (hretained : ∀ i : Fin p ⊕ Fin q,
  Sum.elim (site α) (site β) i ≤ 2 * zeroLength α + 1)

include hretained in
/-- With no exterior site, the actual cutoff grading is zero. -/
theorem quaternionicResidualFullGrading_eq_zero : (H) = 0 := by
  have ha : quaternionicResidualRealGradingCoordinates α β = 0 := by
    funext i
    exact if_pos (hretained i)
  apply Subtype.ext
  change quaternionicDiagonalGrading ε hε _ = 0
  simp [quaternionicDiagonalGrading, symplecticDiagonalParameter, ha]

include hretained in
/-- No exterior site means that the residual parabolic is the whole algebra. -/
theorem quaternionicResidualParabolic_eq_top : quaternionicResidualParabolic α β = ⊤ := by
  rw [quaternionicResidualParabolic_eq_fullRoot,
    quaternionicResidualFullGrading_eq_zero α β hretained]
  apply top_unique
  intro X _
  exact cartanGrading_nonnegative_eigenspace_le h 0 0 (by norm_num)
    (by simp)

include hretained in
/-- With no exterior site, the residual radical is zero. -/
theorem quaternionicResidualRadical_eq_bot : quaternionicResidualRadical α β = ⊥ := by
  change quaternionicGradedRadical ε hε _ = ⊥
  rw [quaternionicGradedRadical_eq_fullPositiveRoot,
    quaternionicResidualFullGrading_eq_zero α β hretained]
  apply LieSubalgebra.toSubmodule_injective
  simp [positiveRootSubalgebra]

include hretained in
/-- With no exterior site, the residual Levi is the whole original algebra. -/
theorem quaternionicResidualLevi_eq_top : quaternionicResidualLevi α β = ⊤ := by
  have he := quaternionicResidualParabolic_levi_sup_radical α β
  rw [quaternionicResidualParabolic_eq_top α β hretained,
    quaternionicResidualRadical_eq_bot α β hretained] at he
  apply LieSubalgebra.toSubmodule_injective
  simpa using he.symm

/-- The original cutoff is proper exactly when an exterior site exists. -/
theorem quaternionicResidualParabolic_eq_top_iff :
    quaternionicResidualParabolic α β = ⊤ ↔
      ∀ i : Fin p ⊕ Fin q, Sum.elim (site α) (site β) i ≤ 2 * zeroLength α + 1 := by
  refine ⟨?_, quaternionicResidualParabolic_eq_top α β⟩
  intro hp i
  by_contra hi
  exact quaternionicResidualParabolic_proper α β i (lt_of_not_ge hi) hp

end ClassicalFPP.SectionFive
