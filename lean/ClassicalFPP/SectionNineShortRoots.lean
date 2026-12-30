import Mathlib.LinearAlgebra.Matrix.DotProduct
import ClassicalFPP.SectionNineRealRows

/-! The changes of rows for the group with quaternionic entries.
The complex block and the residual block give short roots in type C. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open Rows
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}


def axis (i : Fin n) : Fin n → ℝ := Pi.single i 1

def row (μ : Fin n → ℕ) : Fin n → ℝ := fun k ↦ μ k

inductive Short : (Fin n → ℝ) → Prop
  | diff (i j : Fin n) (h : i ≠ j) : Short (axis i - axis j)
  | sum (i j : Fin n) (h : i ≠ j) : Short (axis i + axis j)
  | negSum (i j : Fin n) (h : i ≠ j) : Short (-(axis i + axis j))

inductive Positive : (Fin n → ℝ) → Prop
  | diff (i j : Fin n) (h : i < j) : Positive (axis i - axis j)
  | sum (i j : Fin n) : Positive (axis i + axis j)

@[simp] theorem axis_apply (i j : Fin n) : axis i j = if j = i then 1 else 0 := by
  simp [axis, Pi.single_apply]

@[simp] theorem dot_axis (x : Fin n → ℝ) (i) : x ⬝ᵥ axis i = x i := by
  simp [axis, dotProduct, Pi.single_apply]

@[simp] theorem axis_dot (i) (x : Fin n → ℝ) : axis i ⬝ᵥ x = x i := by
  rw [dotProduct_comm,dot_axis]

theorem Short.norm (ha : Short a) : a ⬝ᵥ a = 2 := by
  cases ha with
  | diff i j h | sum i j h | negSum i j h =>
    norm_num [add_dotProduct,sub_dotProduct,neg_dotProduct,dotProduct_neg,h,h.symm]

theorem Positive.norm_pos (ha : Positive a) : 0 < a ⬝ᵥ a := by
  cases ha with
  | diff i j h => rw [Short.norm (.diff i j h.ne)]; norm_num
  | sum i j =>
    rcases eq_or_ne i j with rfl | h
    · norm_num [add_dotProduct]
    rw [Short.norm (.sum i j h)]
    norm_num

theorem Positive.pairing (ha : Positive a) (h : Antitone μ) : 0 ≤ row μ ⬝ᵥ a := by
  cases ha with
  | diff i j hij =>
    rw [dotProduct_sub,dot_axis,dot_axis]
    exact sub_nonneg.mpr (Nat.cast_le.mpr (h hij.le))
  | sum i j =>
    rw [dotProduct_add,dot_axis,dot_axis]
    exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem Short.bound (ha : Short a) (x : Fin n → ℝ) :
    2 * (a ⬝ᵥ x) ≤ 2 + x ⬝ᵥ x := by
  have h : 0 ≤ (a - x) ⬝ᵥ (a - x) := by
    exact Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg _)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,ha.norm,dotProduct_comm x a] at h
  linarith

theorem move_eq (h : Block μ i j) : row (move μ i j) = row μ + (axis i - axis j) := by
  funext k
  have hij := h.lt.ne
  by_cases hi : k = i
  · subst k
    simp [row, move,hij]
  by_cases hj : k = j
  · subst k
    simp [row, move, hi, Nat.cast_sub h.positive, sub_eq_add_neg]
  simp [row, move,hi,hj]

/-- The first two vacant positions in the residual block. -/
structure Residual (μ : Fin n → ℕ) (i j : Fin n) : Prop where
  order : Antitone μ
  adjacent : i.val + 1 = j.val
  before (k) : k < i → 0 < μ k
  empty : μ i = 0

theorem Residual.lt (h : Residual μ i j) : i < j := by
  have := h.adjacent
  omega

theorem Residual.dominant (h : Residual μ i j) : Antitone (insertTwo μ i j) := by
  intro a b hab
  rcases hab.eq_or_lt with rfl|hl
  · exact le_rfl
  have hi : b = i → μ b < μ a := by rintro rfl; rw [h.empty]; exact h.before _ hl
  have hj : b = j → a ≠ i → μ b < μ a := by
    rintro rfl ha
    have := h.adjacent
    have hb := h.order h.lt.le
    rw [h.empty] at hb
    exact lt_of_le_of_lt hb (h.before _ (by omega))
  have := h.order hl.le
  have := h.lt
  unfold insertTwo
  split_ifs <;> omega

theorem insert_eq (μ : Fin n → ℕ) (i j : Fin n) :
    row (insertTwo μ i j) = row μ + (axis i + axis j) := by
  funext a
  simp [insertTwo, row, add_assoc]

end TypeC
end ClassicalFPP.SectionNine
