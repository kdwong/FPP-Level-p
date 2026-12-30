import ClassicalFPP.SectionEightPairSums
import AlgebraicFPP.Symplectic.PositiveAxisTrace

/-! Within an ordered row only equal labels contribute to the compact half-sum of the Levi. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 410000
namespace ClassicalFPP.SectionEight
open SymplecticSum
variable {n : ℕ}

def compactEntry (i j : Fin n) : ℂ :=
  (if i < j then 1 else 0) + (if j < i then -1 else 0)

theorem compactEntry_flip (i j : Fin n) : compactEntry i j = -compactEntry j i := by
  unfold compactEntry
  split_ifs <;> ring

theorem compactEntry_order {k : ℕ} {f : Fin n → Fin k} (h : StrictMono f) (i j : Fin n) :
    compactEntry (f i) (f j) = compactEntry i j := by
  simp only [compactEntry,h.lt_iff_lt]

theorem compactEntry_reverse {k : ℕ} {f : Fin n → Fin k} (h : StrictAnti f) (i j : Fin n) :
    compactEntry (f i) (f j) = -compactEntry i j := by
  rw [← compactEntry_flip]
  simp only [compactEntry,h.lt_iff_gt]

theorem compactEntry_trace {c : Fin n → ℝ} (hc : Antitone c) (i : Fin n) :
    (∑ j, if c j = c i then compactEntry i j else 0) =
      2 * ((n : ℂ) - i.val) - traceEntry c i := by
  have he (j : Fin n) : (if c j = c i then compactEntry i j else 0) +
      ((if c j < c i then (1 : ℂ) else 0) - (if c i < c j then 1 else 0)) =
        compactEntry i j := by
    rcases lt_trichotomy (c j) (c i) with h|h|h
    · have ht : i < j := lt_of_not_ge fun hj ↦ h.not_ge (hc hj)
      simp [compactEntry,h,h.ne,h.not_gt,ht,ht.not_gt]
    · simp [h]
    have ht : j < i := lt_of_not_ge fun hj ↦ h.not_ge (hc hj)
    simp [compactEntry,h,h.ne',h.not_gt,ht,ht.not_gt]
  have hd : ∑ j, compactEntry i j = (n : ℂ) - 1 - 2 * i.val :=
    (difference_sum (Pi.basisFun ℂ (Fin n)) i).symm.trans
      (difference_count (Pi.basisFun ℂ (Fin n)) i)
  have hs := (Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = _) (fun j _ ↦ he j)).trans hd
  rw [Finset.sum_add_distrib] at hs
  rw [traceEntry,Fintype.card_fin,eq_sub_iff_add_eq.mpr hs]
  ring

end ClassicalFPP.SectionEight
