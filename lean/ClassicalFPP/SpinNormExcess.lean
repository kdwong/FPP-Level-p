import ClassicalFPP.SpinWeightNorm
import ClassicalFPP.SpinEndNorm
import Mathlib.Tactic.Ring

namespace ClassicalFPP.SpinClifford

open scoped BigOperators

theorem odd_half_nonneg_exists_nat (m : ℤ) (hm : Odd m) (hn : 0 ≤ (m : ℝ) / 2) :
    ∃ a : ℕ, (m : ℝ) / 2 = a + 1 / 2 := by
  obtain ⟨k, hk⟩ := hm
  have hm₀ : (0 : ℤ) ≤ m := by exact_mod_cast (show (0 : ℝ) ≤ m by linarith)
  have hk₀ : (0 : ℤ) ≤ k := by omega
  have hc : (k : ℝ) = (k.toNat : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hk₀).symm
  refine ⟨k.toNat, ?_⟩
  rw [hk]
  push_cast
  rw [hc]
  ring

/-- The first-coordinate excess gives the precise additional type B norm term. -/
theorem typeB_shifted_norm_first_excess {r : ℕ} (hr : 1 ≤ r) (w : Fin r → ℝ)
    (hhalf : ∀ i, 1 / 2 ≤ w i) (a : ℝ) (ha : w ⟨0, hr⟩ = a + 1 / 2) :
    (∑ i : Fin r, (1 / 2 + twiceCompactRho true i) ^ 2) + a * (4 * (r : ℝ) - 1 + a) ≤
      ∑ i : Fin r, (w i + twiceCompactRho true i) ^ 2 := by
  let j : Fin r := ⟨0, hr⟩
  have hp (i : Fin r) : (1 / 2 + twiceCompactRho true i) ^ 2 ≤
      (w i + twiceCompactRho true i) ^ 2 := by
    have h := absolute_shifted_square_minimum (w i) (twiceCompactRho true i)
      ((hhalf i).trans (le_abs_self _)) (twiceCompactRho_nonneg true i)
    simpa only [abs_of_nonneg (by linarith [hhalf i] : 0 ≤ w i)] using h
  have hs := Finset.single_le_sum (s := Finset.univ)
    (f := fun i : Fin r ↦ (w i + twiceCompactRho true i) ^ 2 -
      (1 / 2 + twiceCompactRho true i) ^ 2)
    (fun i _ ↦ sub_nonneg.mpr (hp i)) (Finset.mem_univ j)
  have hd : twiceCompactRho true j = 2 * (r : ℝ) - 1 := by
    simp [twiceCompactRho, j, Nat.cast_sub hr]
    ring
  have he : (w j + twiceCompactRho true j) ^ 2 -
      (1 / 2 + twiceCompactRho true j) ^ 2 = a * (4 * (r : ℝ) - 1 + a) := by
    rw [ha, hd]
    ring
  rw [he, Finset.sum_sub_distrib] at hs
  linarith

/-- The two-plane norm comparison follows from the actual circle-weight bound. -/
theorem twoPlane_shifted_norm_of_circle_bound {b : ℕ} (hb : 1 ≤ b) (w : Fin b → ℝ)
    (hhalf : ∀ i, 1 / 2 ≤ w i) (a : ℕ) (ha : w ⟨0, hb⟩ = a + 1 / 2)
    (k : ℕ) (hk : 2 ≤ k) (hkb : k ≤ 2 * b + 1) (t : ℝ)
    (ht : max ((k : ℝ) - 1 / 2 - a) 0 ≤ |t|) :
    (∑ i : Fin b, (1 / 2 + twiceCompactRho true i) ^ 2) + ((k : ℝ) - 1 / 2) ^ 2 ≤
      (∑ i : Fin b, (w i + twiceCompactRho true i) ^ 2) + t ^ 2 := by
  have hw := typeB_shifted_norm_first_excess hb w hhalf (a : ℝ) ha
  have hn := twoPlane_end_norm_minimum b k a hb hk hkb
  have hs : max ((k : ℝ) - 1 / 2 - a) 0 ^ 2 ≤ t ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (le_max_right _ _) (abs_nonneg t)).mpr ht
  linarith

end ClassicalFPP.SpinClifford
