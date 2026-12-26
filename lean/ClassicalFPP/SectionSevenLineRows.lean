import ClassicalFPP.SectionSevenNeighbors
import ClassicalFPP.SectionSevenZero

/-! Ambient dominance for every possible constituent in Lemma 7.1. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
open ClassicalFPP.SectionFive (minusculeShift)
set_option autoImplicit false
namespace ClassicalFPP.SectionSeven

variable {a b ε δ t : ℕ} {α : Weight a} {β : Weight b} {w : Fin a → ℤ}

/-- On one factor Clifford multiplication changes the half-spin sign
in even dimension and preserves the spin type in odd dimension. -/
def CliffordRow (ε : ℕ) (α : Weight a) (w : Fin a → ℤ) : Prop :=
  (ε = 1 ∧ w = fun i ↦ (α i : ℤ)) ∨
  (ε = 0 ∧ ∃ i : Fin a, i.val + 1 = a ∧ α i = 0 ∧ w = minusculeShift α (.inr i))

/-- The other factor may also have its first retained half raised. -/
def VectorRow (ε : ℕ) (α : Weight a) (t : ℕ) (w : Fin a → ℤ) : Prop :=
  CliffordRow ε α w ∨
  ∃ i : Fin a, i.val = a - t ∧ α i = 0 ∧ w = minusculeShift α (.inl i)

theorem CliffordRow.neighbor (h : CliffordRow ε α w) (ha : Antitone α) : Neighbor ε α w := by
  rcases h with h | ⟨rfl,i,hi,_,rfl⟩
  · exact Or.inr h
  exact lower_neighbor ⟨fun j hj ↦ by omega, by omega⟩ ha

theorem VectorRow.neighbor (h : VectorRow ε α t w) (ha : Antitone α)
    (ht : t = zeroLength α) : Neighbor ε α w := by
  rcases h with hc | ⟨i, hi, hz, rfl⟩
  · exact hc.neighbor ha
  apply raise_neighbor _ ha
  intro j hj
  rw [hz]
  apply Nat.pos_of_ne_zero
  intro he
  have := (SectionFive.zero_iff_tail ha j).mp he
  change a - zeroLength α ≤ j.val at this
  omega

/-- The factor F has the smaller residual dimension, and its whole
terminal string of halves is retained. This convention also resolves
the tie when both residual dimensions are equal. -/
def Shorter (α : Weight a) (β : Weight b) (ε δ : ℕ) : Prop :=
  2 * zeroRank α β ε δ + ε ≤ 2 * zeroRank β α δ ε + δ ∧
  zeroRank α β ε δ = zeroLength α

theorem shorter (α : Weight a) (β : Weight b) (he : ε ≤ 1) (hd : δ ≤ 1) :
    Shorter α β ε δ ∨ Shorter β α δ ε := by
  interval_cases ε <;> interval_cases δ <;> unfold Shorter zeroRank <;> omega

theorem shorter_dimension (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (h : Shorter α β ε δ) :
    let c := (zeroSet (contents α β ε δ)).card
    2 * zeroLength α + ε = c ∧ 2 * zeroRank β α δ ε + δ = c + (ε + δ) % 2 := by
  obtain ⟨h₁,h₂,_⟩ := zero_dimensions ha hb he hd
  rw [min_eq_left h.1, h.2] at h₁
  rw [max_eq_right h.1] at h₂
  exact ⟨h₁,h₂⟩

/-- The two rows of a possible detecting type in the zero block. -/
def LineRows (α : Weight a) (β : Weight b) (ε δ : ℕ) (w : Fin a → ℤ) (z : Fin b → ℤ) : Prop :=
  (Shorter α β ε δ ∧ VectorRow ε α (zeroRank α β ε δ) w ∧ CliffordRow δ β z) ∨
  (Shorter β α δ ε ∧ CliffordRow ε α w ∧ VectorRow δ β (zeroRank β α δ ε) z)

theorem LineRows.neighbors {z : Fin b → ℤ} (h : LineRows α β ε δ w z)
    (ha : Antitone α) (hb : Antitone β) : Neighbor ε α w ∧ Neighbor δ β z := by
  rcases h with ⟨hs,hw,hz⟩ | ⟨hs,hw,hz⟩
  · exact ⟨hw.neighbor ha hs.2, hz.neighbor hb⟩
  exact ⟨hw.neighbor ha, hz.neighbor hb hs.2⟩

end ClassicalFPP.SectionSeven
