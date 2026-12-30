import SharedGK.Modules.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! A nonzero adjoint weight of a diagonal matrix has zero diagonal coefficients. -/

noncomputable section
open Matrix
set_option autoImplicit false

namespace ClassicalFPP

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem matrix_diagonal_zero_of_nonzero_adjoint_weight
    (d : J → ℂ) (X : Matrix J J ℂ) (z : ℂ) (hz : z ≠ 0)
    (hX : Matrix.diagonal d * X - X * Matrix.diagonal d = z • X) (i : J) :
    X i i = 0 := by
  have h := congrArg (fun Y : Matrix J J ℂ ↦ Y i i) hX
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul] at h
  have he : z * X i i = 0 := by rw [← h]; ring
  exact (mul_eq_zero.mp he).resolve_left hz

/-- Consequently every weighted diagonal trace annihilates every
nonzero adjoint eigenspace of a diagonal matrix. -/
theorem matrix_diagonal_trace_zero_of_nonzero_adjoint_weight
    (d w : J → ℂ) (X : Matrix J J ℂ) (z : ℂ) (hz : z ≠ 0)
    (hX : Matrix.diagonal d * X - X * Matrix.diagonal d = z • X) :
    Matrix.trace (Matrix.diagonal w * X) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [matrix_diagonal_zero_of_nonzero_adjoint_weight d X z hz hX i, mul_zero]

end ClassicalFPP
