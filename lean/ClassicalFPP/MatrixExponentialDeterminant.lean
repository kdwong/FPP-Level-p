import ClassicalFPP.RealMatrixLogDet
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace ClassicalFPP.MatrixNormalization

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "M" => Matrix n n ℂ

/-- The determinant of a matrix exponential is the scalar exponential of
its trace. This follows from the determinant differential at the identity
and the exponential law on a one-dimensional subspace. -/
theorem det_matrixExp (A : M) : (exp A).det = Complex.exp A.trace := by
  let F : ℂ → ℂ := fun t ↦ (exp (t • A)).det
  have h₀ : HasDerivAt F A.trace 0 := by
    have he : HasDerivAt (fun t : ℂ ↦ exp (t • A)) A 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
        (hasDerivAt_exp_smul_const A (0 : ℂ))
    have he₀ : exp ((0 : ℂ) • A) = (1 : M) := by
      rw [zero_smul, NormedSpace.exp_zero]
    exact (hasFDerivAt_det_one (𝕜 := ℂ) (n := n)).comp_hasDerivAt_of_eq 0 he he₀.symm
  have hF (s t : ℂ) : F (s + t) = F s * F t := by
    dsimp only [F]
    rw [add_smul, Matrix.exp_add_of_commute, Matrix.det_mul]
    exact (Commute.refl A).smul_left s |>.smul_right t
  have hd (t : ℂ) : HasDerivAt F (F t * A.trace) t := by
    have h := (h₀.const_mul (F t)).comp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
    simp only [mul_one] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [] with s
    change F s = F t * F (s - t)
    rw [← hF, add_comm t, sub_add_cancel]
  let H : ℂ → ℂ := fun t ↦ F t * Complex.exp (t * -A.trace)
  have hH (t : ℂ) : HasDerivAt H 0 t := by
    have hE : HasDerivAt (fun x : ℂ ↦ Complex.exp (x * -A.trace))
        (Complex.exp (t * -A.trace) * -A.trace) t := by
      simpa only [id_eq, one_mul, mul_one] using ((hasDerivAt_id t).mul_const (-A.trace)).cexp
    have he : F t * A.trace * Complex.exp (t * -A.trace) +
        F t * (Complex.exp (t * -A.trace) * -A.trace) = 0 := by ring
    exact he ▸ (hd t).mul hE
  have heq : H 1 = H 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hH t).differentiableAt) (fun t ↦ (hH t).deriv) 1 0
  have heq' : (exp A).det * Complex.exp (-A.trace) = 1 := by
    simpa [H, F, NormedSpace.exp_zero] using heq
  calc
    (exp A).det = ((exp A).det * Complex.exp (-A.trace)) * Complex.exp A.trace := by
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = _ := by rw [heq', one_mul]

/-- A matrix with purely imaginary trace has an exponential with
determinant of unit modulus. -/
theorem norm_det_matrixExp_eq_one (A : M) (hA : A.trace.re = 0) :
    ‖(exp A).det‖ = 1 := by
  rw [det_matrixExp, Complex.norm_exp, hA, Real.exp_zero]

end ClassicalFPP.MatrixNormalization
