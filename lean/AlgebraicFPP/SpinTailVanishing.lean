import AlgebraicFPP.OrthogonalTailEntries
import ClassicalFPP.SectionSevenResidualWeights

/-! The terminal strings of zero content and the rank of the ambient form. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ClassicalFPP.SectionSeven

variable {a b r t ε δ : ℕ} (hr : r ≤ a) (ht : t ≤ b)
  {α : Weight a} {β : Weight b}

theorem spin_tail_zero
    (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (hm : r = zeroRank α β ε δ) (hn : t = zeroRank β α δ ε)
    (i : Fin r ⊕ Fin t) :
    contents α β ε δ (.inl (tailSlots hr ht i)) = 0 ∧
      Sum.elim α β (tailSlots hr ht i) = 0 := by
  rcases i with i | i
  · have h := (zero_iff_tail ha hb he hd (tailIndex hr i)).mpr (by
      change a - zeroRank α β ε δ ≤ a - r + i.val
      omega)
    exact ⟨h,((spin_zero_iff (ε := ε) ha hb hd _).mp h).1⟩
  have h := (zero_iff_tail hb ha hd he (tailIndex ht i)).mpr (by
    change b - zeroRank β α δ ε ≤ b - t + i.val
    omega)
  exact ⟨h,((spin_zero_iff (ε := δ) hb ha he _).mp h).1⟩

include hr ht in
theorem proper_tail_metric
    (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (hm : r = zeroRank α β ε δ) (hn : t = zeroRank β α δ ε)
    (hz : ¬ ∀ i, contents α β ε δ i = 0)
    (hnz : 2 < Fintype.card (OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t))) :
    (ε + δ) % 2 = 1 ∨ 3 ≤ a + b + ε * δ := by
  have hw : r + t < a + b := by
    by_contra! h
    apply hz
    rintro ((i|j)|k)
    · exact (zero_iff_tail ha hb he hd i).mpr (by omega)
    · exact (zero_iff_tail hb ha hd he j).mpr (by omega)
    rfl
  simp only [OrthogonalCompactIndex,CompactRowIndex,Fintype.card_sum,Fintype.card_fin] at hnz
  interval_cases ε <;> interval_cases δ <;> omega

end ClassicalFPP.SectionSeven
