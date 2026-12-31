import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTwoColumns
import AlgebraicFPP.PlaneWallProjection

/-! Signed rotations on an isolated hyperbolic summand. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.SignedOrder
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ}


namespace PairedLines
open SectionSeven.Axes

open OrdinaryInduction
variable {r : ℕ} {i k : Fin r} (R : PairedLines (Fin r × Bool) J)
    {y : Fin r → ℝ} {t : ℝ}


def Isolated (y : Fin r → ℝ) (i : Fin r) := y i ≠ 0 ∧ ∀ j, |y j| = |y i| → j = i

theorem isolated_commutes (h : Isolated y i) (A : Matrix J J ℂ) (ha : ⁅R.grade y,A⁆ = 0) :
    R.block i * A = A * R.block i := by
  have e : R.grade (part (y i) ∘ y) = R.block i := by
    rw [grade,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [part,h.1]
    intro n _ hn
    simp [part,mt (h.2 n) hn]
  have he := R.part_commute (y i) A ha
  rwa [e,Ring.lie_def,sub_eq_zero] at he

theorem block_square_ne (i : Fin r) : R.block i * R.block i ≠ 0 := by
  intro h
  apply R.nonzero i
  rw [←R.cube i,h,Matrix.zero_mul]

theorem signed_circle (S : Signed R Q 1) (i : Fin r)
    {θ : ℂ} (hθ : θ * θ = -1) (A : (Matrix J J ℂ)ˣ)
    (ha : R.block i * A.val = A.val * R.block i)
    {Y : Matrix J J ℂ} (hy : Y ∈ skewAdjointMatricesLieSubalgebra Q)
    (hk : Yᵀ = -Y) (hc : Y * A.val = A.val * (θ • R.circle i)) :
    ∃ a : ℤˣ, Y = (a.val:ℂ) • (θ • R.circle i) := by
  have can (U V : Matrix J J ℂ) (h : U * A.val = V * A.val) : U = V := by
    simpa only [Matrix.mul_assoc,show A.val * (A⁻¹).val = 1 from A.val_inv,Matrix.mul_one] using
      congrArg (fun Z ↦ Z * (A⁻¹).val) h
  have h' : ⁅R.block i,Y⁆ = 0 := by
    rw [Ring.lie_def,sub_eq_zero]
    apply can
    rw [Matrix.mul_assoc,hc,← Matrix.mul_assoc,ha,Matrix.mul_assoc,Matrix.mul_smul,
      R.circle_commute,Matrix.mul_assoc Y,ha,←Matrix.mul_assoc Y,hc,Matrix.mul_assoc,
      Matrix.smul_mul]
  have hs : R.block i * R.block i * Y = Y := by
    apply can
    rw [Matrix.mul_assoc _ Y,hc,←Matrix.mul_assoc,Matrix.mul_assoc _ _ A.val,ha,
      ←Matrix.mul_assoc _ A.val,ha,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_smul,
      Matrix.mul_smul (R.block i),← Matrix.mul_assoc (R.block i),R.circle_support]
  have he : Y * Y = R.block i * R.block i := by
    apply can
    rw [Matrix.mul_assoc,hc,←Matrix.mul_assoc,hc,Matrix.mul_assoc,Matrix.smul_mul,
      Matrix.mul_smul (R.circle i),smul_smul,hθ,neg_one_smul,R.circle_square,neg_neg,←Matrix.mul_assoc,
      ←ha,Matrix.mul_assoc,←ha,Matrix.mul_assoc]
  obtain ⟨c,rfl⟩ := R.supported_rotation S i hy hk h' hs
  have eq : c ^ 2 = θ ^ 2 := by
    apply smul_left_injective ℂ (R.block_square_ne i)
    dsimp only
    rw [pow_two,pow_two,hθ,neg_one_smul]
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,R.circle_square,smul_neg] at he
    exact neg_eq_iff_eq_neg.mp he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e | e
  · exact ⟨1,by simp [e]⟩
  exact ⟨-1,by simp [e]⟩

#print axioms signed_circle
end PairedLines
end ClassicalFPP.OrdinaryGrading
