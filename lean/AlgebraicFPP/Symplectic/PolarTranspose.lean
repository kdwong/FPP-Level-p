import AlgebraicFPP.Symplectic.PolarFrame
import Mathlib.Algebra.Lie.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! The outer automorphism of the special linear Lie algebra, extended
by the identity on the scalar matrices. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PolarRestriction

variable {I : Type*} {s : I → Bool}

attribute [local instance 100] LieRing.ofAssociativeRing
variable [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def centreTerm (X : M) : ℂ := (2 / (Fintype.card I : ℂ)) * X.trace

def reflected (X : M) : M := centreTerm X • (1 : M) - Xᵀ

theorem reflected_trace [Nonempty I] (X : M) : (reflected X).trace = X.trace := by
  have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [reflected,trace_sub,trace_transpose,trace_smul,trace_one,smul_eq_mul,centreTerm,
    mul_right_comm,div_mul_cancel₀ _ hn,two_mul,add_sub_cancel_right]

theorem reflected_twice [Nonempty I] : Function.Involutive (reflected (I := I)) := by
  intro X
  have he : centreTerm (reflected X) = centreTerm X := by rw [centreTerm,reflected_trace];rfl
  change centreTerm (reflected X) • (1 : M) - (reflected X)ᵀ = X
  rw [he,reflected,transpose_sub,transpose_smul,transpose_one,transpose_transpose,sub_sub_cancel]

theorem reflected_lie (X Y : M) : reflected ⁅X,Y⁆ = ⁅reflected X, reflected Y⁆ := by
  have h : centreTerm ⁅X,Y⁆ = 0 := by
    rw [centreTerm,Ring.lie_def,trace_sub,trace_mul_comm,sub_self,mul_zero]
  have hc (Z : M) (u : ℂ) : ⁅u • (1 : M), Z⁆ = 0 := by rw [smul_lie,Ring.lie_def,one_mul,mul_one,sub_self,smul_zero]
  have hc' (Z : M) (u : ℂ) : ⁅Z, u • (1 : M)⁆ = 0 := by rw [lie_smul,Ring.lie_def,one_mul,mul_one,sub_self,smul_zero]
  simp only [reflected,h,zero_smul,sub_lie,hc,lie_sub,hc',zero_sub,neg_neg]
  simp only [Ring.lie_def,transpose_sub,transpose_mul,neg_sub]

def outerTranspose (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    Matrix I I ℂ ≃ₗ⁅ℂ⁆ Matrix I I ℂ where
  toFun := reflected
  invFun := reflected
  left_inv := reflected_twice
  right_inv := reflected_twice
  map_add' X Y := by
    simp only [reflected,centreTerm,trace_add,mul_add,add_smul,transpose_add]
    abel
  map_smul' a X := by
    simp only [reflected,centreTerm,trace_smul,RingHom.id_apply,smul_eq_mul,transpose_smul,smul_sub,smul_smul]
    rw [mul_left_comm]
  map_lie' {X Y} := reflected_lie X Y

theorem outerTranspose_diagonal [Nonempty I] (i : I) :
    outerTranspose I (single i i 1) = (2 / (Fintype.card I : ℂ)) • (1 : M) - single i i 1 := by
  change reflected _ = _
  rw [reflected,centreTerm,trace_single_eq_same,mul_one,transpose_single]

theorem outerTranspose_cross [Nonempty I] {i j : I} (h : i ≠ j) :
    outerTranspose I (single i j 1) = -single j i 1 := by
  change reflected _ = _
  rw [reflected,centreTerm,trace_single_eq_of_ne _ _ _ h,mul_zero,zero_smul,zero_sub,
    transpose_single]

theorem outerTranspose_scalar [Nonempty I] : outerTranspose I (1 : M) = 1 := by
  have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change reflected _ = _
  rw [reflected,centreTerm,trace_one,div_mul_cancel₀ _ hn,transpose_one,two_smul,
    add_sub_cancel_right]

end ClassicalFPP.PolarRestriction
