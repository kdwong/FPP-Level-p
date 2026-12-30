import AlgebraicFPP.OrthogonalFrameBlocks
import AlgebraicFPP.ReflectionCurve

/-! The reflection in one coordinate of the larger definite summand. -/

noncomputable section
open Matrix
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2400

namespace ClassicalFPP.OrthogonalReflection

variable {N I J : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]


/-- The orthogonal transformation changing the sign of one basis vector. -/
def axisFlip (i : I) : Matrix I I ℝ :=
  Matrix.diagonal (fun j ↦ if j = i then -1 else 1)

theorem axisFlip_transpose (i : I) : (axisFlip i)ᵀ = axisFlip i := by
  simp [axisFlip]

theorem axisFlip_square (i : I) : axisFlip i * axisFlip i = 1 := by
  rw [axisFlip,diagonal_mul_diagonal]
  have he : (fun j : I ↦ (if j = i then (-1 : ℝ) else 1) * (if j = i then -1 else 1)) =
      (fun _ ↦ 1) := by
    funext j
    split <;> norm_num
  rw [he,diagonal_one]

theorem axisFlip_reflect (i : I) (M : Matrix I J ℝ) :
    axisFlip i * M = reflectMatrix (Pi.single i 1) M := by
  have h (x : I → ℝ) : Pi.single i (1 : ℝ) ⬝ᵥ x = x i := by
    simp [dotProduct,Pi.single_apply]
  ext j k
  rw [axisFlip,diagonal_mul,reflectMatrix,of_apply,reflected,h,h]
  by_cases hj : j = i
  · subst j
    simp
    <;> ring
  simp [hj,Pi.single_eq_of_ne]

namespace Frame

variable (A : Frame N I J)

local notation "U" => A.large
local notation "V" => A.small
local notation "D" => A.form
local notation "T" => A.grading

/-- Extend the reflection by the identity on the orthogonal complement. -/
def reflection (i : I) : Matrix N N ℝ :=
  1 + A.rotation (axisFlip i - 1)

theorem reflection_symm (i : I) : (A.reflection i)ᵀ = A.reflection i := by
  rw [reflection,transpose_add,A.rotation_transpose,transpose_sub,
    transpose_one,transpose_one,axisFlip_transpose]

theorem reflection_U (i : I) : A.reflection i * (U) = (U) * axisFlip i := by
  rw [reflection,Matrix.add_mul,Matrix.one_mul,A.rotation_U,Matrix.mul_sub,
    Matrix.mul_one]
  abel

theorem reflection_V (i : I) : A.reflection i * (V) = (V) := by
  rw [reflection,Matrix.add_mul,Matrix.one_mul,A.rotation_V,add_zero]

theorem reflection_U' (i : I) : (U)ᵀ * A.reflection i = axisFlip i * (U)ᵀ := by
  simpa only [transpose_mul,A.reflection_symm,axisFlip_transpose] using
    congrArg Matrix.transpose (A.reflection_U i)

theorem reflection_V' (i : I) : (V)ᵀ * A.reflection i = (V)ᵀ := by
  simpa only [transpose_mul,A.reflection_symm] using
    congrArg Matrix.transpose (A.reflection_V i)

theorem reflection_square (i : I) : A.reflection i * A.reflection i = 1 := by
  have h : A.reflection i * A.rotation (axisFlip i - 1) =
      -A.rotation (axisFlip i - 1) := by
    rw [rotation,← Matrix.mul_assoc,← Matrix.mul_assoc,A.reflection_U,
      Matrix.mul_assoc (U),Matrix.mul_sub,axisFlip_square,Matrix.mul_one,
      ← neg_sub,Matrix.mul_neg,Matrix.neg_mul]
  conv_lhs => rhs; rw [reflection]
  rw [Matrix.mul_add,Matrix.mul_one,h,reflection,add_assoc,add_neg_cancel,add_zero]

theorem reflection_form (i : I) : A.reflection i * (D) = (D) * A.reflection i := by
  rw [reflection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    (A.rotation_form _).1,(A.rotation_form _).2]

theorem reflection_grading (i : I) : A.reflection i * (T) = (T) * A.reflection i := by
  rw [reflection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    (A.rotation_grading _).1,(A.rotation_grading _).2]

theorem reflection_fixed (i : I) (X : Matrix N N ℝ) (hx : A.Lies X)
    (hu : X * (U) = 0) : A.reflection i * X * A.reflection i = X := by
  rw [reflection,Matrix.add_mul,Matrix.one_mul,rotation, Matrix.mul_assoc _ (U)ᵀ,
    A.vanishing hx hu,Matrix.mul_zero,add_zero,Matrix.mul_add,Matrix.mul_one,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.zero_mul,Matrix.zero_mul,add_zero]

theorem reflection_rotation (i : I) (Y : Matrix I I ℝ) :
    A.reflection i * A.rotation Y * A.reflection i =
      A.rotation (axisFlip i * Y * axisFlip i) := by
  rw [rotation,← Matrix.mul_assoc (A.reflection i),← Matrix.mul_assoc (A.reflection i),
    A.reflection_U, Matrix.mul_assoc _ (U)ᵀ,A.reflection_U',rotation]
  simp only [Matrix.mul_assoc]

theorem reflection_rectangular (i : I) (M : Matrix I J ℝ) :
    A.reflection i * A.rectangular M * A.reflection i =
      A.rectangular (reflectMatrix (Pi.single i 1) M) := by
  rw [← axisFlip_reflect,rectangular,Matrix.mul_add,Matrix.add_mul,
    ← Matrix.mul_assoc (A.reflection i),← Matrix.mul_assoc (A.reflection i),A.reflection_U,
    ← Matrix.mul_assoc (A.reflection i),← Matrix.mul_assoc (A.reflection i),A.reflection_V,
    Matrix.mul_assoc _ (V)ᵀ,A.reflection_V',Matrix.mul_assoc _ (U)ᵀ,A.reflection_U',
    rectangular,transpose_mul,axisFlip_transpose]
  simp only [Matrix.mul_assoc]

end Frame
end ClassicalFPP.OrthogonalReflection
