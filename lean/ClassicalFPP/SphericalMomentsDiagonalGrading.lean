import ClassicalFPP.SphericalMomentsProjection
import Mathlib.Tactic.Abel

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open Matrix
variable {T : Type*} [Fintype T] [DecidableEq T]
local notation "Mat" => Matrix T T ℂ
local notation "Big" => Matrix (T ⊕ T) (T ⊕ T) ℂ

/-- The grading with heights $1$ and $-1$ on the two active blocks. -/
def diagonalGrading (T : Type*) [DecidableEq T] : Matrix (T ⊕ T) (T ⊕ T) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

theorem diagonalGrading_square : diagonalGrading T * diagonalGrading T = 1 := by
  simp only [diagonalGrading,Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.zero_mul,
    Matrix.mul_zero,Matrix.neg_mul,Matrix.mul_neg,neg_neg,neg_zero,zero_add,add_zero,Matrix.fromBlocks_one]

theorem diagonalGrading_trace : Matrix.trace (diagonalGrading T) = 0 := by
  rw [diagonalGrading,trace_blocks,Matrix.trace_neg,add_neg_cancel]

theorem trace_diagonalGrading (Y : Big) :
    Matrix.trace (Y * diagonalGrading T) + Matrix.trace Y =
      2 * Matrix.trace Y.toBlocks₁₁ := by
  rw [← Matrix.fromBlocks_toBlocks Y]
  simp only [diagonalGrading,Matrix.fromBlocks_multiply,Matrix.mul_one,Matrix.zero_mul,
    Matrix.mul_zero,Matrix.mul_neg,zero_add,add_zero,trace_blocks,Matrix.trace_neg,
    Matrix.toBlocks_fromBlocks₁₁]
  ring

/-- An upper triangular matrix has adjoint weights zero and two. -/
theorem diagonalGrading_upper (Y : Big) (h : Y.toBlocks₂₁ = 0) :
    let X := diagonalGrading T
    X * (X*Y - Y*X) - (X*Y - Y*X) * X = (X*Y - Y*X) + (X*Y - Y*X) := by
  dsimp only
  rw [← Matrix.fromBlocks_toBlocks Y,h]
  simp only [diagonalGrading,sub_eq_add_neg,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add,
    Matrix.fromBlocks_neg,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_neg,Matrix.neg_mul,neg_neg,neg_zero,zero_add,add_zero,neg_add_cancel,add_neg_cancel]
  <;> congr 1 <;> abel

end ClassicalFPP.SphericalMoments
