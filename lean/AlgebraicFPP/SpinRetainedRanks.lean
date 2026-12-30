import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenLineRows
import AlgebraicFPP.SpinRealFrame
import AlgebraicFPP.SpinZeroDimensions

/-! The zero block of Lemma 7.1, with the choice of shorter row in Proposition 7.2. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 640000

namespace ClassicalFPP.SectionSeven
open Axes

variable {a b m n c d ε δ : ℕ} {α : Weight a} {β : Weight b}

/-- The shorter row supplies the vector representation. In equal
dimensions the two alternatives can have different ambient dominance
conditions, recorded by the two propositions. -/
def ShortSide {L R : Type} (f : RealFrame L R n c) (left right : Prop) : Prop :=
  match f with
  | .first _ _ => right
  | .second _ _ => left

theorem full_zero_ranks (ha : Antitone α) (hb : Antitone β)
    (he : ε ≤ 1) (hd : δ ≤ 1) (hz : ∀ i, contents α β ε δ i = 0) :
    zeroRank α β ε δ = a ∧ zeroRank β α δ ε = b := by
  have h₁ (i : Fin a) : spinContent α β ε δ i = 0 := hz (.inl (.inl i))
  have h₂ (i : Fin b) : spinContent β α δ ε i = 0 := hz (.inl (.inr i))
  rw [← zeroRank_eq_card ha hb he hd, ← zeroRank_eq_card hb ha hd he]
  simp [h₁,h₂]

theorem whole_short_side (ha : Antitone α) (hb : Antitone β)
    (he : ε ≤ 1) (hd : δ ≤ 1) (hz : ∀ i, contents α β ε δ i = 0)
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b))
      (c+d) c) : ShortSide f (Shorter α β ε δ) (Shorter β α δ ε) := by
  obtain ⟨h₁,h₂⟩ := full_zero_ranks ha hb he hd hz
  rcases f with ⟨u,v⟩|⟨u,v⟩
  · have hu := Fintype.card_congr u
    have hv := Fintype.card_congr v
    simp only [CompactRowIndex,Fintype.card_sum,Fintype.card_fin] at hu hv
    exact (show Shorter β α δ ε from
      ⟨by omega,le_antisymm (min_le_left _ _) ((SectionFive.zeroLength_le β).trans h₂.ge)⟩)
  have hu := Fintype.card_congr u
  have hv := Fintype.card_congr v
  simp only [CompactRowIndex,Fintype.card_sum,Fintype.card_fin] at hu hv
  exact (show Shorter α β ε δ from
    ⟨by omega,le_antisymm (min_le_left _ _) ((SectionFive.zeroLength_le α).trans h₁.ge)⟩)

/-- Passing to the two retained rows is idempotent. -/
theorem retained_zero_ranks (hm : m = zeroRank α β ε δ) (hn : n = zeroRank β α δ ε) :
    zeroRank (0 : Weight m) (0 : Weight n) ε δ = m ∧
    zeroRank (0 : Weight n) (0 : Weight m) δ ε = n := by
  have z (k) : SectionFive.zeroLength (0 : Weight k) = k := by
    simp [SectionFive.zeroLength]
  unfold zeroRank at *
  simp only [z m, z n]
  omega

theorem retained_zero_contents (he : ε ≤ 1) (hd : δ ≤ 1)
    (hm : m = zeroRank α β ε δ) (hn : n = zeroRank β α δ ε) :
    ∀ i, contents (0 : Weight m) (0 : Weight n) ε δ i = 0 := by
  obtain ⟨hu,hv⟩ := retained_zero_ranks hm hn
  rintro ((i|j)|k)
  · exact (zero_iff_tail (α := (0 : Weight m)) (β := (0 : Weight n))
      (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) he hd i).mpr (by rw [hu]; omega)
  · exact (zero_iff_tail (α := (0 : Weight n)) (β := (0 : Weight m))
      (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) hd he j).mpr (by rw [hv]; omega)
  · rfl

theorem retained_zero_count (ha : Antitone α) (hb : Antitone β)
    (he : ε ≤ 1) (hd : δ ≤ 1)
    (hm : m = zeroRank α β ε δ) (hn : n = zeroRank β α δ ε) :
    (zeroSet (contents (0 : Weight m) (0 : Weight n) ε δ)).card =
      (zeroSet (contents α β ε δ)).card := by
  obtain ⟨hu,hv⟩ := retained_zero_ranks hm hn
  rw [zero_card (α := (0 : Weight m)) (β := (0 : Weight n))
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) he hd,zero_card ha hb he hd,hu,hv,hm,hn]

theorem exists_retained_frame (ha : Antitone α) (hb : Antitone β)
    (he : ε ≤ 1) (hd : δ ≤ 1)
    (hm : m = zeroRank α β ε δ) (hn : n = zeroRank β α δ ε)
    (hc : (zeroSet (contents α β ε δ)).card = c) (hr : (ε + δ) % 2 = d) :
    ∃ f : RealFrame (CompactRowIndex (Fin ε) (Fin m)) (CompactRowIndex (Fin δ) (Fin n))
      (c+d) c, ShortSide f (Shorter α β ε δ) (Shorter β α δ ε) := by
  have h := zero_dimensions ha hb he hd
  dsimp only at h
  rw [hc,hr,← hm,← hn] at h
  rcases shorter α β he hd with hl|hl
  · have hle := hl.1
    have h₁ : Fintype.card (CompactRowIndex (Fin ε) (Fin m)) = c := by
      simp only [CompactRowIndex,Fintype.card_sum,Fintype.card_fin]; omega
    have h₂ : Fintype.card (CompactRowIndex (Fin δ) (Fin n)) = c+d := by
      simp only [CompactRowIndex,Fintype.card_sum,Fintype.card_fin]; omega
    exact ⟨.second (Fintype.equivFinOfCardEq h₂).symm (Fintype.equivFinOfCardEq h₁).symm,hl⟩
  have hle := hl.1
  have h₁ : Fintype.card (CompactRowIndex (Fin ε) (Fin m)) = c+d := by
    simp only [CompactRowIndex,Fintype.card_sum,Fintype.card_fin]; omega
  have h₂ : Fintype.card (CompactRowIndex (Fin δ) (Fin n)) = c := by
    simp only [CompactRowIndex,Fintype.card_sum,Fintype.card_fin]; omega
  exact ⟨.first (Fintype.equivFinOfCardEq h₁).symm (Fintype.equivFinOfCardEq h₂).symm,hl⟩

end ClassicalFPP.SectionSeven
