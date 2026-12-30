import SharedGK.Modules.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Lie.OfAssociative

/-! The two definite orthogonal summands of the kernel of a compact grading. -/

noncomputable section
open Matrix
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2400

namespace ClassicalFPP.OrthogonalReflection

variable {N I J : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

/-- An orthonormal basis of the zero eigenspace of a skew grading,
written in two groups of columns according to the signature form.
The sign of the signature form is chosen so the larger group is positive. -/
structure Frame (N I J : Type) [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] where
  form : Matrix N N ℝ
  grading : Matrix N N ℝ
  large : Matrix N I ℝ
  small : Matrix N J ℝ
  form_symm : formᵀ = form
  grading_skew : gradingᵀ = -grading
  left : largeᵀ * large = 1
  right : smallᵀ * small = 1
  cross : largeᵀ * small = 0
  positive : form * large = large
  negative : form * small = -small
  left_zero : grading * large = 0
  right_zero : grading * small = 0
  complete : ∀ M : Matrix N I ℝ, grading * M = 0 →
    large * (largeᵀ * M) + small * (smallᵀ * M) = M

namespace Frame

variable (A : Frame N I J)

local notation "U" => A.large
local notation "V" => A.small
local notation "D" => A.form
local notation "T" => A.grading

theorem cross' : (V)ᵀ * (U) = 0 := by
  simpa using congrArg Matrix.transpose A.cross

theorem positive' : (U)ᵀ * (D) = (U)ᵀ := by
  simpa only [transpose_mul,A.form_symm] using congrArg Matrix.transpose A.positive

theorem negative' : (V)ᵀ * (D) = -(V)ᵀ := by
  simpa only [transpose_mul,A.form_symm,transpose_neg] using congrArg Matrix.transpose A.negative

theorem left_zero' : (U)ᵀ * (T) = 0 := by
  simpa [A.grading_skew] using congrArg Matrix.transpose A.left_zero

theorem right_zero' : (V)ᵀ * (T) = 0 := by
  simpa [A.grading_skew] using congrArg Matrix.transpose A.right_zero

/-- The compact endomorphism on the larger summand. -/
def rotation (Y : Matrix I I ℝ) : Matrix N N ℝ := (U) * Y * (U)ᵀ

/-- The off-diagonal endomorphism determined by the rectangular block. -/
def rectangular (M : Matrix I J ℝ) : Matrix N N ℝ :=
  (U) * M * (V)ᵀ + (V) * Mᵀ * (U)ᵀ

theorem rotation_transpose (Y : Matrix I I ℝ) : (A.rotation Y)ᵀ = A.rotation Yᵀ := by
  simp [rotation,Matrix.mul_assoc]

theorem rectangular_transpose (M : Matrix I J ℝ) : (A.rectangular M)ᵀ = A.rectangular M := by
  simp [rectangular,Matrix.mul_assoc,add_comm]

theorem rotation_U (Y : Matrix I I ℝ) : A.rotation Y * (U) = (U) * Y := by
  rw [rotation, Matrix.mul_assoc, A.left,Matrix.mul_one]

theorem rotation_V (Y : Matrix I I ℝ) : A.rotation Y * (V) = 0 := by
  rw [rotation, Matrix.mul_assoc, A.cross, Matrix.mul_zero]

theorem rectangular_U (M : Matrix I J ℝ) : A.rectangular M * (U) = (V) * Mᵀ := by
  simp only [rectangular,Matrix.add_mul,Matrix.mul_assoc,A.cross',A.left,
    Matrix.mul_one,Matrix.mul_zero,zero_add]

theorem rotation_form (Y : Matrix I I ℝ) :
    A.rotation Y * (D) = A.rotation Y ∧ (D) * A.rotation Y = A.rotation Y := by
  constructor
  · rw [rotation,Matrix.mul_assoc,A.positive']
  rw [rotation,← Matrix.mul_assoc,← Matrix.mul_assoc,A.positive]

theorem rotation_grading (Y : Matrix I I ℝ) :
    A.rotation Y * (T) = 0 ∧ (T) * A.rotation Y = 0 := by
  constructor
  · rw [rotation,Matrix.mul_assoc,A.left_zero',Matrix.mul_zero]
  rw [rotation,← Matrix.mul_assoc,← Matrix.mul_assoc,A.left_zero,Matrix.zero_mul,Matrix.zero_mul]

end Frame
end ClassicalFPP.OrthogonalReflection
