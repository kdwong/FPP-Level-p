import ClassicalFPP.SectionSevenEndMatrices

/-! Infinitesimal rotations on the compact Grassmannian of real
two-planes in dimension four, evaluated at the first coordinate plane.
All identities extend complex linearly. -/

noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ClassicalFPP.SectionSeven.Grassmannian

abbrev Axis := Two ⊕ Two
abbrev Mat := Matrix Axis Axis ℂ
abbrev Pair := Two × Two

def rotation (a : Pair) : Mat :=
  Matrix.single (.inr a.2) (.inl a.1) 1 - Matrix.single (.inl a.1) (.inr a.2) 1

def metric (A B : Mat) : ℂ := -(A * B).trace / 2
def height (Y : Mat) : ℂ := Y.toBlocks₁₁.trace

/-- Differentiate exp(-tR) Y exp(tR) at t = 0. -/
def tangent (a : Pair) (Y : Mat) : Mat := Y * rotation a - rotation a * Y

theorem metric_formula (a b : Pair) : metric (rotation a) (rotation b) = if a = b then 1 else 0 := by
  rw [metric, rotation, sub_mul, trace_sub, trace_single_mul, trace_single_mul]
  rcases a with ⟨i, j⟩
  rcases b with ⟨k, l⟩
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp_all [rotation, eq_comm]

theorem rotation_skew (a : Pair) : (rotation a)ᵀ = -rotation a := by
  simp [rotation]

theorem gradient (a : Pair) (Y : Mat) :
    height (tangent a Y) =
      Y (.inl a.1) (.inr a.2) + Y (.inr a.2) (.inl a.1) := by
  rcases a with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [height, tangent, trace, rotation, Matrix.toBlocks₁₁, Fin.sum_univ_two,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.single_apply]

theorem gradient_symmetric (a : Pair) (Y : Mat) (hs : Yᵀ = Y) :
    height (tangent a Y) = 2 * Y (.inl a.1) (.inr a.2) := by
  have h : Y (.inr a.2) (.inl a.1) = Y (.inl a.1) (.inr a.2) :=
    congrArg (fun A : Mat ↦ A (.inl a.1) (.inr a.2)) hs
  rw [gradient, h, two_mul]

theorem second (a : Pair) (Y : Mat) :
    height (tangent a (tangent a Y)) =
      2 * (Y (.inr a.2) (.inr a.2) - Y (.inl a.1) (.inl a.1)) := by
  rw [gradient]
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [tangent, rotation, Matrix.mul_apply, Matrix.single_apply] <;> ring

/-- The positive Laplacian is minus the sum of the four second derivatives. -/
theorem laplacian (Y : Mat) (h : Y.trace = 0) :
    -∑ a : Pair, height (tangent a (tangent a Y)) = 8 * height Y := by
  simp only [second, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [height, trace, diag_apply, toBlocks₁₁, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.of_apply] at h ⊢
  linear_combination -4 * h

/-- The compact tangent in the parabolic decomposition has the
off-diagonal block of Y. -/
def compactPart (Y : Mat) : Mat :=
  Matrix.fromBlocks 0 (-Y.toBlocks₂₁ᵀ) Y.toBlocks₂₁ 0

theorem parabolic_decomposition (Y : Mat) :
    (compactPart Y)ᵀ = -compactPart Y ∧
    (Y - compactPart Y).toBlocks₂₁ = 0 ∧
    (Y - compactPart Y).toBlocks₁₁ = Y.toBlocks₁₁ ∧
    (Y - compactPart Y).toBlocks₂₂ = Y.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext (i | i) (j | j) <;> simp [compactPart]
  all_goals ext i j; simp [compactPart, toBlocks₁₁, toBlocks₂₁, toBlocks₂₂]

theorem metric_gradient (a : Pair) (Y : Mat) (hs : Yᵀ = Y) :
    2 * metric (rotation a) (compactPart Y) = height (tangent a Y) := by
  rw [gradient_symmetric _ _ hs]
  have h : Y (.inr a.2) (.inl a.1) = Y (.inl a.1) (.inr a.2) :=
    congrArg (fun A : Mat ↦ A (.inl a.1) (.inr a.2)) hs
  rw [← h]
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [metric, trace, rotation, compactPart, Fin.sum_univ_two, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.single_apply, toBlocks₂₁]

/-- Trace on the four root spaces of Hom(F,E), divided by two. -/
def halfDensity (Y : Mat) : ℂ :=
  (∑ a : Pair, (Y (.inl a.1) (.inl a.1) - Y (.inr a.2) (.inr a.2))) / 2

theorem split_density (Y : Mat) (h : Y.trace = 0) (x y : ℂ) :
    x * Y.toBlocks₁₁.trace + y * Y.toBlocks₂₂.trace + halfDensity Y =
      (x - y + 2) * height Y := by
  simp only [halfDensity, Fintype.sum_prod_type, height, trace, diag_apply, toBlocks₁₁,
    toBlocks₂₂, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.of_apply] at h ⊢
  linear_combination (y - 1) * h

end ClassicalFPP.SectionSeven.Grassmannian
