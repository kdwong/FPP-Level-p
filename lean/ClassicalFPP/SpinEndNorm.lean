import SharedGK.Modules.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace ClassicalFPP.SpinClifford

/-- The excess-norm bound for the two-plane spin end is nonnegative. -/
theorem twoPlane_end_norm_excess_nonneg (b a : ℕ) (q : ℝ)
    (hb : 1 ≤ b) (hq : 0 ≤ q) (hqb : q ≤ 2 * (b : ℝ) + 1 / 2) :
    0 ≤ (a : ℝ) * (4 * (b : ℝ) - 1 + a) + max (q - a) 0 ^ 2 - q ^ 2 := by
  by_cases ha : a = 0
  · simp [ha, max_eq_left hq]
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ha)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have ha₀ : (0 : ℝ) ≤ a := by linarith
  by_cases hqa : 0 ≤ q - a
  · rw [max_eq_left hqa]
    have h := mul_nonneg ha₀ (show 0 ≤ 4 * (b : ℝ) - 1 + 2 * a - 2 * q by linarith)
    nlinarith
  · rw [max_eq_right (le_of_not_ge hqa)]
    have h₁ := mul_nonneg (show 0 ≤ (a : ℝ) - q by linarith)
      (show 0 ≤ (a : ℝ) + q by linarith)
    have h₂ := mul_nonneg ha₀ (show 0 ≤ 4 * (b : ℝ) - 1 by linarith)
    nlinarith

/-- The source circle weight in the permitted degree range attains the asserted norm lower bound. -/
theorem twoPlane_end_norm_minimum (b k a : ℕ) (hb : 1 ≤ b) (hk : 2 ≤ k)
    (hkb : k ≤ 2 * b + 1) :
    ((k : ℝ) - 1 / 2) ^ 2 ≤
      (a : ℝ) * (4 * (b : ℝ) - 1 + a) + max ((k : ℝ) - 1 / 2 - a) 0 ^ 2 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkb' : (k : ℝ) ≤ 2 * (b : ℝ) + 1 := by exact_mod_cast hkb
  have h := twoPlane_end_norm_excess_nonneg b a ((k : ℝ) - 1 / 2)
    hb (by linarith) (by linarith)
  linarith

/-- The boundary degree permits a second equality case; no uniqueness of the lowest type is asserted. -/
theorem twoPlane_end_norm_excess_eq_zero_iff (b a : ℕ) (q : ℝ)
    (hb : 1 ≤ b) (hq : 0 ≤ q) (hqb : q ≤ 2 * (b : ℝ) + 1 / 2) :
    (a : ℝ) * (4 * (b : ℝ) - 1 + a) + max (q - a) 0 ^ 2 - q ^ 2 = 0 ↔
      a = 0 ∨ a = 1 ∧ q = 2 * (b : ℝ) + 1 / 2 := by
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb
  constructor
  · intro hE
    by_cases ha : a = 0
    · exact Or.inl ha
    have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ha)
    by_cases hqa : 0 ≤ q - a
    · rw [max_eq_left hqa] at hE
      have hm : (a : ℝ) * (4 * (b : ℝ) - 1 + 2 * a - 2 * q) = 0 := by nlinarith
      have ha₀ : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      have hl := (mul_eq_zero.mp hm).resolve_left ha₀
      have ha' : a = 1 := by
        have har : (a : ℝ) = 1 := by linarith
        exact_mod_cast har
      refine Or.inr ⟨ha', ?_⟩
      rw [ha'] at hl
      norm_num at hl
      linarith
    · rw [max_eq_right (le_of_not_ge hqa)] at hE
      have h₁ := mul_nonneg (show 0 ≤ (a : ℝ) - q by linarith)
        (show 0 ≤ (a : ℝ) + q by linarith)
      have h₂ := mul_pos (show (0 : ℝ) < a by linarith)
        (show 0 < 4 * (b : ℝ) - 1 by linarith)
      nlinarith
  · rintro (rfl | ⟨rfl, rfl⟩)
    · simp [max_eq_left hq]
    · norm_num only [Nat.cast_one]
      rw [max_eq_left (show 0 ≤ 2 * (b : ℝ) + 1 / 2 - 1 by linarith)]
      nlinarith

end ClassicalFPP.SpinClifford
