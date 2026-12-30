import SharedGK.Modules.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace ClassicalFPP.SpinClifford

open scoped BigOperators

/-- Twice the compact half-sum in decreasing orthogonal coordinates: type B if `odd`, type D otherwise. -/
def twiceCompactRho (odd : Bool) {r : ℕ} (i : Fin r) : ℝ :=
  2 * ((r - 1 - i.val : ℕ) : ℝ) + if odd then 1 else 0

theorem twiceCompactRho_nonneg (odd : Bool) {r : ℕ} (i : Fin r) :
    0 ≤ twiceCompactRho odd i := by
  unfold twiceCompactRho
  split <;> positivity

theorem odd_int_half_abs_ge (m : ℤ) (hm : Odd m) : (1 / 2 : ℝ) ≤ |(m : ℝ) / 2| := by
  have hm₀ : m ≠ 0 := by intro h; subst m; norm_num at hm
  have hi : 1 ≤ |m| := by have hp := abs_pos.mpr hm₀; omega
  have hr : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hi
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem absolute_shifted_square_minimum (x s : ℝ) (hx : 1 / 2 ≤ |x|) (hs : 0 ≤ s) :
    (1 / 2 + s) ^ 2 ≤ (|x| + s) ^ 2 := by
  have h := mul_nonneg (show 0 ≤ |x| - 1 / 2 by linarith)
    (show 0 ≤ |x| + 1 / 2 + 2 * s by linarith)
  nlinarith

theorem absolute_shifted_square_eq_iff (x s : ℝ) (hx : 1 / 2 ≤ |x|) (hs : 0 ≤ s) :
    (|x| + s) ^ 2 = (1 / 2 + s) ^ 2 ↔ |x| = 1 / 2 := by
  constructor
  · intro he
    have hp : (|x| - 1 / 2) * (|x| + 1 / 2 + 2 * s) = 0 := by nlinarith
    have hn : |x| + 1 / 2 + 2 * s ≠ 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hn)
  · intro he; rw [he]

theorem shifted_square_eq_absolute (x s : ℝ) (h : 0 ≤ x ∨ s = 0) :
    (x + s) ^ 2 = (|x| + s) ^ 2 := by
  rcases h with h | rfl
  · rw [abs_of_nonneg h]
  · simp only [add_zero, sq_abs]

/-- The type D dominance inequalities make every coordinate before the last nonnegative. -/
theorem typeD_nonneg_or_rho_zero {r : ℕ} (w : Fin r → ℝ)
    (hdom : ∀ i j, i < j → w j ≤ w i ∧ -w j ≤ w i) (i : Fin r) :
    0 ≤ w i ∨ twiceCompactRho false i = 0 := by
  by_cases hi : i.val + 1 < r
  · have h := hdom i ⟨i.val + 1, hi⟩ (by change i.val < i.val + 1; omega)
    exact Or.inl (by linarith [h.1, h.2])
  · right
    have hz : r - 1 - i.val = 0 := by omega
    simp [twiceCompactRho, hz]

theorem typeD_shifted_norm_minimum {r : ℕ} (w : Fin r → ℝ)
    (hhalf : ∀ i, 1 / 2 ≤ |w i|)
    (hdom : ∀ i j, i < j → w j ≤ w i ∧ -w j ≤ w i) :
    ∑ i : Fin r, (1 / 2 + twiceCompactRho false i) ^ 2 ≤
      ∑ i : Fin r, (w i + twiceCompactRho false i) ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  rw [shifted_square_eq_absolute _ _ (typeD_nonneg_or_rho_zero w hdom i)]
  exact absolute_shifted_square_minimum _ _ (hhalf i) (twiceCompactRho_nonneg false i)

theorem typeB_shifted_norm_minimum {r : ℕ} (w : Fin r → ℝ)
    (hhalf : ∀ i, 1 / 2 ≤ |w i|) (hdom : ∀ i, 0 ≤ w i) :
    ∑ i : Fin r, (1 / 2 + twiceCompactRho true i) ^ 2 ≤
      ∑ i : Fin r, (w i + twiceCompactRho true i) ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  rw [shifted_square_eq_absolute _ _ (Or.inl (hdom i))]
  exact absolute_shifted_square_minimum _ _ (hhalf i) (twiceCompactRho_nonneg true i)

end ClassicalFPP.SpinClifford
