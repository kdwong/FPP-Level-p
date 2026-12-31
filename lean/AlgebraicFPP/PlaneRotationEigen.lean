import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCircleSigns
import AlgebraicFPP.PlaneWallSupport
import AlgebraicFPP.PlaneTangentCircles

/-! The eigenvalues of a double rotation on the fine linear centralizer. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 2700
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.PairedLines
open SectionSeven.SignedOrder
attribute [local instance 100] LieRing.ofAssociativeRing


variable {J : Type} [Fintype J] [DecidableEq J]
local notation "M" => Matrix J J ℂ

theorem rotation_eigen {D X : M} (hn : X ≠ 0)
    (he : D * D * X = X * (D * D)) (hc : D * D * D = D)
    {w : ℂ} (h : ⁅(2:ℂ) • D,X⁆ = w • X) :
    w = 0 ∨ w = 4 ∨ w = -4 := by
  by_cases hz : w = 0
  · exact Or.inl hz
  right
  have hv : D * X + X * D = 0 := by
    apply (smul_eq_zero.mp (show w • (D * X + X * D) = 0 from ?_)).resolve_left hz
    rw [smul_add,← Matrix.mul_smul,← Matrix.smul_mul,←h,smul_lie,Ring.lie_def,
      Matrix.mul_smul,Matrix.smul_mul,←smul_add,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,
      he,Matrix.mul_assoc D X,Matrix.mul_assoc X,sub_add_sub_cancel,sub_self,smul_zero]
  have hk : (4:ℂ) • (D * X) = w • X := by
    rw [smul_lie,Ring.lie_def,eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hv : X * D + D * X = 0),
      sub_neg_eq_add,←two_smul ℂ,smul_smul] at h
    convert h using 2
    norm_num
  have hX : D * D * X = X := by
    apply smul_right_injective (Matrix J J ℂ) hz
    change w • (D * D * X) = w • X
    rw [←Matrix.mul_smul,←hk,Matrix.mul_smul,←Matrix.mul_assoc,hc]
  have e : (w * w) • X = ((4:ℂ) * 4) • X := by
    rw [←smul_smul,←smul_smul,←hk,smul_comm,←Matrix.mul_smul,←hk,
      Matrix.mul_smul,←Matrix.mul_assoc,hX]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq,sq]; exact smul_left_injective ℂ hn e)


theorem grade_eigen {r : ℕ} (R : PairedLines (Fin r × Bool) J) (i : Fin r) (a : Grade r)
    {X : M} (hn : X ≠ 0) (hc : ⁅R.grade a.val,X⁆ = 0)
    {θ w : ℂ} (hθ : θ * θ = -1) (h : ⁅(2:ℂ) • θ • R.circle i,X⁆ = w • X) :
    w = 0 ∨ w = 4 ∨ w = -4 := by
  have he := R.isolated_commutes (Wall.isolated_regular a i) X hc
  have hsq : (θ • R.circle i) * (θ • R.circle i) = R.block i * R.block i := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hθ,neg_one_smul,R.circle_square,neg_neg]
  apply rotation_eigen hn _ _ h
  · rw [hsq,Matrix.mul_assoc,he,←Matrix.mul_assoc,he,Matrix.mul_assoc]
  rw [hsq,Matrix.mul_smul,R.circle_support]

#print axioms grade_eigen
end ClassicalFPP.OrdinaryGrading.PairedLines
