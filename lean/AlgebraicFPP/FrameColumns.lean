import AlgebraicFPP.OrthogonalFrame

/-! The two summands of the zero eigenspace in orthonormal coordinates. -/

noncomputable section
open Matrix
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2400

namespace ClassicalFPP.OrthogonalReflection

variable {N I J : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]


variable {K : Type} [Fintype K] [DecidableEq K]

/-- Matrix of the inclusion of a coordinate subspace. -/
def columns (u : I ↪ N) : Matrix N I ℝ :=
  Matrix.of fun n i ↦ if n = u i then 1 else 0

theorem mul_columns (u : I ↪ N) (M : Matrix K N ℝ) (k : K) (i : I) :
    (M * columns u) k i = M k (u i) := by
  simp [columns,Matrix.mul_apply]

theorem columns_transpose_mul (u : I ↪ N) (M : Matrix N K ℝ) (i : I) (k : K) :
    ((columns u)ᵀ * M) i k = M (u i) k := by
  simp [columns,Matrix.mul_apply]

theorem columns_mul_apply (u : I ↪ N) (M : Matrix I K ℝ) (i : I) (k : K) :
    (columns u * M) (u i) k = M i k := by
  simp [columns,Matrix.mul_apply,u.injective.eq_iff]

theorem columns_mul_away (u : I ↪ N) (M : Matrix I K ℝ) (n : N) (k : K)
    (hn : ∀ i, n ≠ u i) : (columns u * M) n k = 0 := by
  simp [columns,Matrix.mul_apply,hn]

theorem columns_orthonormal (u : I ↪ N) : (columns u)ᵀ * columns u = 1 := by
  ext i j
  rw [mul_columns,transpose_apply,columns,of_apply,Matrix.one_apply]
  simp [u.injective.eq_iff,eq_comm]

theorem columns_cross (u : I ↪ N) (v : J ↪ N) (hd : ∀ i j, u i ≠ v j) :
    (columns u)ᵀ * columns v = 0 := by
  ext i j
  rw [columns_transpose_mul]
  simp [columns,hd]

/-- Orthonormal coordinates on the two definite summands of the
kernel of a real skew matrix. -/
structure Coordinates (N I J : Type) [Fintype N] [DecidableEq N]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] where
  form : Matrix N N ℝ
  grading : Matrix N N ℝ
  u : I ↪ N
  v : J ↪ N
  form_symm : formᵀ = form
  grading_skew : gradingᵀ = -grading
  disjoint : ∀ i j, u i ≠ v j
  positive : form * columns u = columns u
  negative : form * columns v = -columns v
  left_zero : grading * columns u = 0
  right_zero : grading * columns v = 0
  support : ∀ {K : Type} [Fintype K] [DecidableEq K] (M : Matrix N K ℝ),
    grading * M = 0 → ∀ n k, (∀ i, n ≠ u i) → (∀ j, n ≠ v j) → M n k = 0

namespace Coordinates
variable (C : Coordinates N I J)

/-- Interchanging the two summands changes the sign of the form. -/
def swap : Coordinates N J I where
  form := -C.form
  grading := C.grading
  u := C.v
  v := C.u
  form_symm := by rw [transpose_neg,C.form_symm]
  grading_skew := C.grading_skew
  disjoint := fun i j ↦ (C.disjoint j i).symm
  positive := by rw [Matrix.neg_mul,C.negative,neg_neg]
  negative := by rw [Matrix.neg_mul,C.positive]
  left_zero := C.right_zero
  right_zero := C.left_zero
  support := fun M hm n k hn hn' ↦ C.support M hm n k hn' hn

theorem complete (M : Matrix N K ℝ) (hm : C.grading * M = 0) :
    columns C.u * ((columns C.u)ᵀ * M) + columns C.v * ((columns C.v)ᵀ * M) = M := by
  ext n k
  rw [Matrix.add_apply]
  by_cases hu : ∃ i, n = C.u i
  · obtain ⟨i,rfl⟩ := hu
    rw [columns_mul_apply,columns_transpose_mul,columns_mul_away _ _ _ _ (C.disjoint i),add_zero]
  have hu' := not_exists.mp hu
  rw [columns_mul_away _ _ _ _ hu',zero_add]
  by_cases hv : ∃ j, n = C.v j
  · obtain ⟨j,rfl⟩ := hv
    rw [columns_mul_apply,columns_transpose_mul]
  rw [columns_mul_away _ _ _ _ (not_exists.mp hv),C.support M hm n k hu' (not_exists.mp hv)]

def frame : Frame N I J where
  form := C.form
  grading := C.grading
  large := columns C.u
  small := columns C.v
  form_symm := C.form_symm
  grading_skew := C.grading_skew
  left := columns_orthonormal _
  right := columns_orthonormal _
  cross := columns_cross _ _ C.disjoint
  positive := C.positive
  negative := C.negative
  left_zero := C.left_zero
  right_zero := C.right_zero
  complete := C.complete

end Coordinates
end ClassicalFPP.OrthogonalReflection
