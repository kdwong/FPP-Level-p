import SharedGK.Modules.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum

/-! The extreme eigenspaces of a commutator with a tripotent. -/
noncomputable section
namespace ClassicalFPP
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

/-- If $T^3=T$ and
$(\operatorname{ad} T)^2 X=4X$, then $X$ takes its values in the
sum of the two nonzero eigenspaces. -/
theorem support_of_adjoint_square (T X : M) (ht : T*T*T = T)
    (hx : T * (T*X-X*T) - (T*X-X*T)*T = (4:ℂ) • X) :
    T*T*X = X := by
  let Q : M := 1 - T*T
  have hz : Q*T = 0 := by rw [show Q = 1-T*T from rfl,Matrix.sub_mul,ht,Matrix.one_mul,sub_self]
  have he := congrArg (fun Y : M ↦ Q * Y) hx
  change Q * (T * (T*X-X*T) - (T*X-X*T)*T) = Q * ((4:ℂ) • X) at he
  have hq : Q * (T*X-X*T) = -(Q*X*T) := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,hz,Matrix.zero_mul,zero_sub]
  rw [Matrix.mul_sub,← Matrix.mul_assoc Q T,hz,Matrix.zero_mul,
    ← Matrix.mul_assoc Q _ T,hq,Matrix.neg_mul,zero_sub,neg_neg,Matrix.mul_smul] at he
  have h₁ : (Q*X*T*T)*T*T = Q*X*T*T := by
    calc
      _ = Q*X*(T*T*T)*T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [ht]
  have h₂ : ((4:ℂ) * 4 - 4) • (Q*X) = 0 := by
    have h := h₁
    conv_lhs at h => lhs; lhs; rw [he]
    rw [Matrix.smul_mul,Matrix.smul_mul,he,smul_smul] at h
    rw [sub_smul,h,sub_self]
  have h₃ : Q*X = 0 := (smul_eq_zero.mp h₂).resolve_left (by norm_num)
  rw [show Q = 1-T*T from rfl,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at h₃
  exact h₃.symm

end ClassicalFPP
