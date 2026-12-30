import ClassicalFPP.SectionEightExchangeOrder
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic.Linarith

/-! Weights of the difference of two adjacent axes on the Levi
subalgebra of their sum. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SignedSpectrum
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {r : ℕ}
local notation "I" => Fin (r+1)
local notation "W" => SignedSpectrum.Index (Fin (r+1))

/-- Heights associated with the sum and the difference of the axes. -/
def pairHeight (a b : Fin r) : Fin r → ℝ := Pi.single a 1 + Pi.single b 1
def differenceHeight (a b : Fin r) : Fin r → ℝ := Pi.single a 1 - Pi.single b 1

variable (a b : Fin r)
local notation "S" => pairHeight a b
local notation "D" => differenceHeight a b

private theorem nonnegative_pair (j : Fin r) : 0 ≤ S j := by
  simp only [pairHeight,Pi.add_apply,Pi.single_apply]
  split_ifs <;> norm_num

private theorem difference_zero (j : Fin r) (h : S j = 0) : D j = 0 := by
  simp only [pairHeight,differenceHeight,Pi.add_apply,Pi.sub_apply,Pi.single_apply] at h ⊢
  split_ifs at * <;> norm_num at *

private theorem same_side (h : a < b) (i j : Fin r) (he : regularHeight j ≤ regularHeight i)
    (hs : S i = S j) : D i - D j = 0 ∨ D i - D j = 2 := by
  have h₀ : i ≤ j := not_lt.mp (fun he' ↦
    (not_lt_of_ge he) ((regularHeight_lt _ _).mpr he'))
  have hn := h.ne
  by_cases hi : i = a
  · subst i
    by_cases hj : j = a
    · rw [hj]
      exact Or.inl (sub_self _)
    by_cases hk : j = b
    · subst j
      right
      norm_num [differenceHeight,Pi.single_apply,hn,hn.symm]
    simp [pairHeight,Pi.single_apply,hj,hk,hn] at hs
  by_cases hk : i = b
  · subst i
    have hj : j ≠ a := by omega
    by_cases hj' : j = b
    · rw [hj']
      exact Or.inl (sub_self _)
    simp [pairHeight,Pi.single_apply,hj,hj',hn.symm] at hs
  have hsi : S i = 0 := by simp [pairHeight,Pi.single_apply,hi,hk]
  exact Or.inl (by rw [difference_zero a b i hsi,difference_zero a b j (hs.symm.trans hsi),
    sub_self])

/-- On the nonnegative part of the finer grading, the possible
differences of the active weights at equal sum-height are zero and two. -/
theorem difference_values (hab : a < b) (i j : SignedSpectrum.Index (Fin r))
    (he : value regularHeight j ≤ value regularHeight i) (hs : value (S) i = value (S) j) :
    value (D) i - value (D) j = 0 ∨ value (D) i - value (D) j = 2 := by
  rcases i with _|(i|i) <;> rcases j with _|(j|j) <;> simp only [value] at he hs ⊢
  · exact Or.inl (sub_self _)
  · rw [difference_zero a b j hs.symm]
    exact Or.inl (sub_self _)
  · rw [difference_zero a b j (neg_eq_zero.mp hs.symm),neg_zero]
    exact Or.inl (sub_self _)
  · rw [difference_zero a b i hs]
    exact Or.inl (sub_self _)
  · exact same_side a b hab i j he hs
  · have hi := nonnegative_pair a b i
    have hj := nonnegative_pair a b j
    rw [difference_zero a b i (by linarith),difference_zero a b j (by linarith),neg_zero]
    exact Or.inl (sub_self _)
  · rw [difference_zero a b i (neg_eq_zero.mp hs),neg_zero]
    exact Or.inl (sub_self _)
  · have hi := nonnegative_pair a b i
    have hj := nonnegative_pair a b j
    rw [difference_zero a b i (by linarith),difference_zero a b j (by linarith),neg_zero]
    exact Or.inl (sub_self _)
  rw [show -(D i) - -(D j) = D j - D i by abel]
  exact same_side a b hab j i (neg_le_neg_iff.mp he) (neg_inj.mp hs).symm

end ClassicalFPP.SectionEight
