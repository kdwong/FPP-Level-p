import ClassicalFPP.SectionSevenFullRow

/-! Extension of a change on the retained spin rows by the
original exterior coordinates. The factor carrying the defining
representation must retain its entire string of halves. -/

noncomputable section
open ClassicalFPP.SectionSix
open ClassicalFPP.SectionFive (minusculeShift)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 570000

namespace ClassicalFPP.SectionSeven

variable {a b r ε δ : ℕ} {α : Weight a} {β : Weight b} {w : Fin r → ℤ}

theorem zeroRank_bound (α : Weight a) (β : Weight b) (ε δ : ℕ) :
    zeroRank α β ε δ ≤ a :=
  (min_le_left _ _).trans (SectionFive.zeroLength_le α)

theorem half_at_tail (ha : Antitone α) (hr : r ≤ a) (ht : r ≤ zeroLength α)
    (i : Fin r) : α (tailIndex hr i) = 0 := by
  apply (SectionFive.zero_iff_tail ha _).mpr
  change a - zeroLength α ≤ a - r + i.val
  omega

def tailAxis (hr : r ≤ a) : CompactRowIndex (Fin ε) (Fin r) →
    CompactRowIndex (Fin ε) (Fin a) :=
  Sum.map id (Sum.map (tailIndex hr) (tailIndex hr))

theorem CliffordRow.extend (h : CliffordRow ε (0 : Weight r) w)
    (ha : Antitone α) (hr : r ≤ a) (ht : r ≤ zeroLength α) :
    ∃ s : CompactRowIndex (Fin ε) (Fin r), w = addAxis 0 s ∧
      CliffordRow ε α (addAxis α (tailAxis hr s)) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,i,hi,_,rfl⟩
  · exact ⟨.inl 0,rfl,.inl ⟨rfl,rfl⟩⟩
  refine ⟨.inr (.inr i),rfl,.inr ⟨rfl,tailIndex hr i,?_,half_at_tail ha hr ht i,rfl⟩⟩
  change a - r + i.val + 1 = a
  omega

theorem VectorRow.extend (h : VectorRow ε (0 : Weight r) r w)
    (ha : Antitone α) (hr : r ≤ a) (ht : r ≤ zeroLength α) :
    ∃ s : CompactRowIndex (Fin ε) (Fin r), w = addAxis 0 s ∧
      VectorRow ε α r (addAxis α (tailAxis hr s)) := by
  rcases h with hc | ⟨i,hi,_,rfl⟩
  · obtain ⟨s,hs,hc'⟩ := hc.extend ha hr ht
    exact ⟨s,hs,.inl hc'⟩
  refine ⟨.inr (.inl i),rfl,.inr ⟨tailIndex hr i,?_,half_at_tail ha hr ht i,rfl⟩⟩
  change a - r + i.val = a - r
  omega

end ClassicalFPP.SectionSeven
