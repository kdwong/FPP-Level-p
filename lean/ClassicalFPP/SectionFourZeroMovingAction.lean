import ClassicalFPP.OrdinaryInductionEvaluation
import ClassicalFPP.SectionFourMovingSignEvaluation

/-! The moving evaluated action for the actual minimal real symplectic parabolic. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

section MovingEvaluation

variable {n : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]
local notation "K₀" => originalSymplecticCartanPair n
local notation "N₀" => originalZeroFinePrincipalData n
local notation "A₀" => ℂ ⊗[ℝ] (compactSymplecticCoordinateAlgebra n : Type)
local notation "g₀" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

/-- In normalized minimal induction the change of the evaluated Lie
algebra action is the moving diagonal functional times the common
evaluation of the two compact intertwiners. -/
theorem zeroPrincipal_moving_evaluated_action_sub
    (Z : PairModule (zeroSignCartanPair n))
    (c : TauCeti.Comodule ℂ (A₀) U)
    (ν : Module.Dual ℂ (Fin n → ℂ)) (E : Finset (Fin n)) (v : ℂ)
    (f₁ : let _ := c; let _ := ((N₀).principal Z ν).coaction; Hom ℂ A₀ U ((N₀).principal Z ν).V)
    (f₂ : let _ := c; let _ := ((N₀).principal Z (ν + v • zeroMovingLineDirection E)).coaction
      Hom ℂ A₀ U ((N₀).principal Z (ν + v • zeroMovingLineDirection E)).V)
    (he : ∀ u : U,
      (N₀).induction.parameterEvaluation (K₀).preservesBracket ((N₀).split.character ν) Z (f₁ u) =
      (N₀).induction.parameterEvaluation (K₀).preservesBracket
        ((N₀).split.character (ν + v • zeroMovingLineDirection E)) Z (f₂ u))
    (X : g₀) (u : U) :
    (N₀).induction.parameterEvaluation (K₀).preservesBracket
      ((N₀).split.character (ν + v • zeroMovingLineDirection E)) Z
        (((N₀).principal Z (ν + v • zeroMovingLineDirection E)).action X (f₂ u)) -
    (N₀).induction.parameterEvaluation (K₀).preservesBracket ((N₀).split.character ν) Z
      (((N₀).principal Z ν).action X (f₁ u)) =
    (v * zeroMovingLineEvaluation E X) •
      (N₀).induction.parameterEvaluation (K₀).preservesBracket ((N₀).split.character ν) Z (f₁ u) := by
  let _ := c
  let ζ := v • zeroMovingLineEvaluation E
  refine (N₀).induction.parameterEvaluation_action_sub_of_matched_compact_maps
    (K₀).preservesBracket Z (U := U) (χ₁ := (N₀).split.character ν)
    (χ₂ := (N₀).split.character (ν + v • zeroMovingLineDirection E)) f₁ f₂ he ζ ?_ ?_ ?_ X u
  · intro Y
    change (zeroSplitParameterCharacter n (ν + v • zeroMovingLineDirection E)).differential Y -
      (zeroSplitParameterCharacter n ν).differential Y = v * zeroMovingLineEvaluation E Y.val
    rw [zeroMovingLineEvaluation_differential ν E v Y, add_sub_cancel_left]
  · intro Y
    have hY : (K₀).inclusion Y ∈ (K₀).k := by
      rw [← show (K₀).inclusion.range = (K₀).k from (K₀).range_eq_fixed]
      exact ⟨Y, rfl⟩
    change v * zeroMovingLineEvaluation E ((K₀).inclusion Y) = 0
    rw [zeroMovingLineEvaluation_compact_zero E ⟨_, hY⟩, mul_zero]
  · change (zeroSplitParabolic n).toSubmodule ⊔ (K₀).inclusion.range.toSubmodule = ⊤
    rw [(K₀).range_eq_fixed]
    exact zeroSplitParabolic_tangent_sum

end MovingEvaluation

end ClassicalFPP.SectionFour
