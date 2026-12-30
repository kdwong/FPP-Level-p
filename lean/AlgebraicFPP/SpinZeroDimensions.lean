import ClassicalFPP.SectionSevenZero
import ClassicalFPP.SectionSixPairedBasis

/-! In the all-zero case the two full real rows have equal lengths
or differ by one. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false

namespace ClassicalFPP.SectionSeven

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}

theorem whole_spin_dimensions (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (hz : ∀ i, contents α β ε δ i = 0) :
    let c := (zeroSet (contents α β ε δ)).card
    let d := (ε + δ) % 2
    let p := Fintype.card (CompactRowIndex (Fin ε) (Fin a))
    let q := Fintype.card (CompactRowIndex (Fin δ) (Fin b))
    (p = c + d ∧ q = c) ∨ (q = c + d ∧ p = c) := by
  have h₁ : zeroRank α β ε δ = a := by
    have h (i : Fin a) : spinContent α β ε δ i = 0 := hz (.inl (.inl i))
    rw [← zeroRank_eq_card ha hb he hd]
    simp [h]
  have h₂ : zeroRank β α δ ε = b := by
    have h (i : Fin b) : spinContent β α δ ε i = 0 := hz (.inl (.inr i))
    rw [← zeroRank_eq_card hb ha hd he]
    simp [h]
  have h := zero_dimensions ha hb he hd
  dsimp only at h
  rw [h₁,h₂] at h
  simp only [CompactRowIndex,Fintype.card_sum,Fintype.card_fin]
  omega

end ClassicalFPP.SectionSeven
