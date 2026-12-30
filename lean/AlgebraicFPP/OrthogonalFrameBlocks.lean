import AlgebraicFPP.OrthogonalFrame

/-! Decomposition of the real orthogonal centralizer relative to the
larger definite summand of the kernel. -/

noncomputable section
open Matrix
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2400

namespace ClassicalFPP.OrthogonalReflection

variable {N I J : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

namespace Frame

variable (A : Frame N I J)

local notation "U" => A.large
local notation "V" => A.small
local notation "D" => A.form
local notation "T" => A.grading

/-- The infinitesimal isometries commuting with the grading. -/
def Lies (X : Matrix N N ℝ) : Prop :=
  Xᵀ * (D) = (D) * -X ∧ (T) * X = X * (T)

theorem Lies.sub {A : Frame N I J} {X Y : Matrix N N ℝ}
    (hx : A.Lies X) (hy : A.Lies Y) : A.Lies (X - Y) := by
  constructor
  · rw [transpose_sub,Matrix.sub_mul,hx.1,hy.1,← Matrix.mul_sub,neg_sub_neg,neg_sub]
  rw [Matrix.mul_sub,Matrix.sub_mul,hx.2,hy.2]

theorem rotation_neg (Y : Matrix I I ℝ) :
    A.rotation (-Y) = -A.rotation Y := by
  simp [rotation]

theorem rotation_lies (Y : Matrix I I ℝ) (hY : Yᵀ = -Y) : A.Lies (A.rotation Y) := by
  constructor
  · rw [A.rotation_transpose,hY,A.rotation_neg,Matrix.neg_mul,Matrix.mul_neg,
      (A.rotation_form Y).1,(A.rotation_form Y).2]
  rw [(A.rotation_grading Y).1,(A.rotation_grading Y).2]

theorem rectangular_lies (M : Matrix I J ℝ) : A.Lies (A.rectangular M) := by
  constructor
  · rw [A.rectangular_transpose,rectangular,Matrix.add_mul, Matrix.mul_assoc _ _ (D),
      Matrix.mul_assoc _ (U)ᵀ (D), A.negative', A.positive',Matrix.mul_neg,
      Matrix.mul_neg, Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
      A.positive,← Matrix.mul_assoc (D),← Matrix.mul_assoc (D), A.negative,
      Matrix.neg_mul, Matrix.neg_mul,neg_add, neg_neg]
  rw [rectangular,Matrix.add_mul,Matrix.mul_assoc _ _ (T),Matrix.mul_assoc _ (U)ᵀ (T),
    A.right_zero',A.left_zero',Matrix.mul_zero,Matrix.mul_zero,Matrix.mul_add,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,A.left_zero,
    ← Matrix.mul_assoc (T),← Matrix.mul_assoc (T),A.right_zero]
  simp

theorem rotation_rectangular (Y : Matrix I I ℝ) (M : Matrix I J ℝ) :
    A.rotation Y * A.rectangular M = (U) * (Y * M) * (V)ᵀ := by
  rw [rectangular,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,A.rotation_U,
    ← Matrix.mul_assoc (A.rotation Y),← Matrix.mul_assoc (A.rotation Y),A.rotation_V,
    Matrix.zero_mul,Matrix.zero_mul,add_zero,Matrix.mul_assoc (U) Y M]

theorem bracket_rectangular (Y : Matrix I I ℝ) (hY : Yᵀ = -Y) (M : Matrix I J ℝ) :
    A.rotation Y * A.rectangular M - A.rectangular M * A.rotation Y =
      A.rectangular (Y * M) := by
  have h := congrArg Matrix.transpose (A.rotation_rectangular Y M)
  rw [transpose_mul,A.rectangular_transpose,A.rotation_transpose,hY,A.rotation_neg,
    Matrix.mul_neg,transpose_mul,transpose_mul,transpose_transpose,
    ← Matrix.mul_assoc] at h
  rw [sub_eq_add_neg,h,A.rotation_rectangular]
  rfl

theorem block_skew (X : Matrix N N ℝ) (hx : A.Lies X) :
    ((U)ᵀ * (X * (U)))ᵀ = -((U)ᵀ * (X * (U))) := by
  have h := congrArg (fun Z ↦ (U)ᵀ * (Z * (U))) hx.1
  rw [Matrix.mul_assoc Xᵀ, A.positive, Matrix.mul_assoc (D),
    ← Matrix.mul_assoc (U)ᵀ (D),A.positive',Matrix.neg_mul,Matrix.mul_neg] at h
  rw [transpose_mul,transpose_transpose,transpose_mul,Matrix.mul_assoc,h]

theorem vanishing {X : Matrix N N ℝ} (hx : A.Lies X) (hu : X * (U) = 0) :
    (U)ᵀ * X = 0 := by
  have h := congrArg (fun Z ↦ (U)ᵀ * Z) hx.1
  rw [← Matrix.mul_assoc,← transpose_mul,hu,transpose_zero,Matrix.zero_mul,
    ← Matrix.mul_assoc,A.positive',Matrix.mul_neg] at h
  exact neg_eq_zero.mp h.symm

/-- Every centralizing infinitesimal isometry splits into an operator
annihilating the larger summand, a rectangular operator, and a rotation
on the larger summand. -/
theorem decompose (X : Matrix N N ℝ) (hx : A.Lies X) :
    ∃ Z, A.Lies Z ∧ Z * (U) = 0 ∧ ∃ M Y, Yᵀ = -Y ∧
      X = Z + A.rectangular M + A.rotation Y := by
  let Y := (U)ᵀ * (X * (U))
  let M := ((V)ᵀ * (X * (U)))ᵀ
  have hy := A.block_skew X hx
  have he := A.complete (X * (U)) (by
    rw [← Matrix.mul_assoc,hx.2,Matrix.mul_assoc,A.left_zero,Matrix.mul_zero])
  refine ⟨X - A.rotation Y - A.rectangular M,
    (hx.sub (A.rotation_lies Y hy)).sub (A.rectangular_lies M),?_,M,Y,hy,?_⟩
  · rw [Matrix.sub_mul,Matrix.sub_mul,A.rotation_U,A.rectangular_U,
      ← sub_add_eq_sub_sub,sub_eq_zero]
    unfold M Y
    rw [transpose_transpose,he]
  rw [sub_add_cancel,sub_add_cancel]

theorem bracket_fixed (X : Matrix N N ℝ) (hx : A.Lies X)
    (hu : X * (U) = 0) (Y : Matrix I I ℝ) :
    A.rotation Y * X - X * A.rotation Y = 0 := by
  rw [rotation,Matrix.mul_assoc _ (U)ᵀ,A.vanishing hx hu,Matrix.mul_zero,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.zero_mul,Matrix.zero_mul,sub_zero]

end Frame
end ClassicalFPP.OrthogonalReflection
