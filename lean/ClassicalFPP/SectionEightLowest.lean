import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Rev
import ClassicalFPP.SectionEightSites

/-! The lowest compact norm of the determinant and half-determinant characters. -/
noncomputable section
namespace ClassicalFPP.SectionEight
variable {n : ℕ} {m : Fin n → ℤ} {t : ℤ}

/-- Coordinates of four times the compact half-sum in the standard order. -/
def compactShift (i : Fin n) : ℤ := 2 * n - 2 - 4 * i.val

theorem compactShift_rev (i : Fin n) : compactShift i.rev = -compactShift i := by
  unfold compactShift
  rw [Fin.val_rev]
  omega

/-- The squared norm on the doubled weight lattice, including the shift
by twice the compact half-sum before doubling. -/
def shiftedNorm (m : Fin n → ℤ) : ℤ := ∑ i, (m i + compactShift i)^2

theorem opposite_sum (hm : Antitone m) (ht : -1 ≤ t ∧ t ≤ 1)
    (hp : ∀ i, m i % 2 = t % 2) (i : Fin n) :
    (t + compactShift i)^2 + (t + compactShift i.rev)^2 ≤
      (m i + compactShift i)^2 + (m i.rev + compactShift i.rev)^2 := by
  have hsq (j : Fin n) : t^2 ≤ m j ^ 2 := by
    have := hp j
    have h : |t| ≤ |m j| := by
      simp only [abs_eq_max_neg]
      omega
    exact sq_le_sq.mpr h
  have hmul : 0 ≤ (m i - m i.rev) * compactShift i := by
    rcases le_total i i.rev with h | h
    · apply mul_nonneg (sub_nonneg.mpr (hm h))
      change i.val ≤ i.rev.val at h
      rw [Fin.val_rev] at h
      unfold compactShift
      omega
    apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm h))
    change i.rev.val ≤ i.val at h
    rw [Fin.val_rev] at h
    unfold compactShift
    omega
  rw [compactShift_rev]
  linarith [hsq i,hsq i.rev]

theorem lowest_character (hm : Antitone m) (ht : -1 ≤ t ∧ t ≤ 1)
    (hp : ∀ i, m i % 2 = t % 2) :
    shiftedNorm (fun _ : Fin n ↦ t) ≤ shiftedNorm m := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ opposite_sum hm ht hp i)
  have hr (f : Fin n → ℤ) : ∑ i : Fin n, f i.rev = ∑ i, f i := Equiv.sum_comp Fin.revPerm f
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    hr (fun j ↦ (t + compactShift j)^2),hr (fun j ↦ (m j + compactShift j)^2)] at h
  unfold shiftedNorm
  linarith

end ClassicalFPP.SectionEight
