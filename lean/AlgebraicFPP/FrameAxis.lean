import AlgebraicFPP.FrameColumns
import AlgebraicFPP.FrameReflection

/-! The coordinate reflection of the summand is the same elementary
reflection in the ambient orthogonal Lie algebra. -/

noncomputable section
open Matrix
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2400

namespace ClassicalFPP.OrthogonalReflection

variable {N I J : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]


theorem Coordinates.reflection_eq (C : Coordinates N I J) (i : I) :
    C.frame.reflection i = axisFlip (C.u i) := by
  have h (n : N) (j : I) :
      C.frame.reflection i n (C.u j) = axisFlip (C.u i) n (C.u j) := by
    have he : C.frame.reflection i * columns C.u = columns C.u * axisFlip i :=
      C.frame.reflection_U i
    rw [← mul_columns C.u (C.frame.reflection i) n j,he,axisFlip,axisFlip,Matrix.mul_diagonal,diagonal_apply]
    by_cases hn : n = C.u j
    · subst n
      simp [columns,C.u.injective.eq_iff]
    simp [columns,hn]
  ext n m
  by_cases hm : ∃ j, m = C.u j
  · obtain ⟨j,rfl⟩ := hm
    exact h n j
  by_cases hn : ∃ j, n = C.u j
  · obtain ⟨j,rfl⟩ := hn
    rw [← C.frame.reflection_symm i,← axisFlip_transpose (C.u i),transpose_apply,
      transpose_apply,h]
  have hn' := not_exists.mp hn
  change (1 + columns C.u * (axisFlip i - 1) * (columns C.u)ᵀ : Matrix N N ℝ) n m = _
  rw [Matrix.add_apply,Matrix.mul_assoc,columns_mul_away _ _ _ _ hn',add_zero]
  simp [axisFlip,diagonal_apply,Matrix.one_apply,hn' i]

end ClassicalFPP.OrthogonalReflection
