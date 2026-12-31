import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveLowestWeight
import ClassicalFPP.SectionSevenRowCost
import ClassicalFPP.SectionSevenPlanes

/-! The compact norm comparison of §7.3, p. 55. The supporting
slopes at the prescribed integral coordinates suffice. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 570000
namespace ClassicalFPP.SectionSeven
open SectionFive (prefixSum weighted_sum_nonneg)

/-- The slope at the last permitted degree remains a supporting slope,
including the tie of the two consecutive strings. -/
theorem plane_support {m a : ℕ} (ha : a ≤ 2 * m + 2) (p q : ℕ) :
    (a : ℤ) * (a + 1) + 2 * a * ((p : ℤ) + q - a) ≤
      (p : ℤ) * (p + 1) + (q : ℤ) * (q + 4 * m + 3) := by
  have h₁ : 0 ≤ ((p : ℤ) - a) * ((p : ℤ) - a + 1) := by
    rcases le_or_gt a p with h|h
    · exact mul_nonneg (by omega) (by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h₂ : 0 ≤ (q : ℤ) * (q + 4 * m + 3 - 2 * a : ℤ) := by
    by_cases hq : q = 0
    · simp [hq]
    exact mul_nonneg (by omega) (by omega)
  linarith

variable {r m : ℕ}

def evenExcess (p : Fin r → ℕ) (i : Fin r) : ℤ :=
  (p i : ℤ) * (p i + 1 + 4 * ((r : ℤ) - i.val - 1))

def oddExcess (m : ℕ) (q : Fin r → ℕ) (i : Fin r) : ℤ :=
  (q i : ℤ) * (q i + 4 * m + 3 + 4 * ((r : ℤ) - i.val - 1))

theorem mixed_minimum (a p q : Fin r → ℕ)
    (ha : Antitone a) (hb : ∀ i, a i ≤ 2 * m + 2)
    (h : ∀ k, k ≤ r → prefixSum (fun i ↦ (a i : ℤ)) k ≤
      prefixSum (fun i ↦ (p i : ℤ) + q i) k) :
    ∑ i, evenExcess a i ≤ (∑ i, evenExcess p i) + ∑ i, oddExcess m q i := by
  let w (i : Fin r) : ℤ := 2 * a i + 4 * ((r : ℤ) - i.val - 1)
  let d (i : Fin r) : ℤ := (p i : ℤ) + q i - a i
  have hw : Antitone w := by
    intro i k hik
    have := ha hik
    have : i.val ≤ k.val := hik
    dsimp [w]
    omega
  have hn (i : Fin r) : 0 ≤ w i := by dsimp [w]; omega
  have hd (k : ℕ) (hk : k ≤ r) : 0 ≤ prefixSum d k := by
    have he : prefixSum d k = prefixSum (fun i ↦ (p i : ℤ) + q i) k -
        prefixSum (fun i ↦ (a i : ℤ)) k := by
      simp only [prefixSum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp [d]
    rw [he]
    exact sub_nonneg.mpr (h k hk)
  have hs := weighted_sum_nonneg w d hw hn hd
  refine le_trans (le_add_of_nonneg_right hs) ?_
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  dsimp [evenExcess,oddExcess,w,d]
  linarith [plane_support (hb i) (p i) (q i)]

#print axioms mixed_minimum
end ClassicalFPP.SectionSeven
