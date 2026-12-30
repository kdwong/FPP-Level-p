import AlgebraicFPP.Symplectic.OrdinaryMovingFibre
import ClassicalFPP.SectionFourMovingSignEvaluation

/-! The moving evaluated action for the actual minimal real symplectic parabolic. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

section MovingEvaluation

variable {n : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]

private theorem zeroMovingLine_on_parabolic (E : Finset (Fin n)) (Y : zeroSplitParabolic n) :
    zeroMovingLineDirection E (zeroSplitProjection n Y) = zeroMovingLineEvaluation E Y.val := by
  rw [zeroMovingLineDirection, LinearMap.sum_apply]
  rfl

/-- In normalized minimal induction the change of the evaluated Lie
algebra action is the moving diagonal functional times the common
evaluation of the two compact intertwiners. -/
abbrev zeroPrincipal_moving_evaluated_action_sub
    (Z : Representations (zeroSignCartanPair n))
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) U)
    (ν : Module.Dual ℂ (Fin n → ℂ)) (E : Finset (Fin n)) (v : ℂ) :=
  letI := c
  (originalSymplecticCartanPair n).ordinary_moving_fibre
    (M := zeroSignCartanPair n) (U := U) (originalZeroFinePrincipalData n).induction
    (originalZeroFinePrincipalData n).split Z ν (zeroMovingLineDirection E) v
    (zeroMovingLineEvaluation E) zeroSplitParabolic_tangent_sum
    (zeroMovingLine_on_parabolic E) (zeroMovingLineEvaluation_compact_zero E)

end MovingEvaluation

end ClassicalFPP.SectionFour
