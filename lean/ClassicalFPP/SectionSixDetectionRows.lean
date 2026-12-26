import ClassicalFPP.SectionSixRetainedDatum
import ClassicalFPP.SectionSixVectorRule

/-! The defining vector on a complete zero tail and on a row ending in ones. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionFive (minusculeShift)
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionSix
variable {a b s u ε δ : ℕ} {α : Weight a} {β : Weight b} {w : Fin a → ℤ}

/-- Raise the first zero. At an even end both extensions to the connected
special orthogonal group are allowed. At full odd height the defining
tensor product contains the original weight. -/
def RaiseTail (ε : ℕ) (α : Weight a) (w : Fin a → ℤ) : Prop :=
  (∃ i : Fin a, i.val = a - zeroLength α ∧ α i = 0 ∧
    (w = minusculeShift α (.inl i) ∨
      ε = 0 ∧ i.val + 1 = a ∧ w = minusculeShift α (.inr i))) ∨
  (ε = 1 ∧ zeroLength α = 0 ∧ w = fun i ↦ (α i : ℤ))

/-- Remove the last box of the first column, in a row ending in ones. -/
def LowerOne (α : Weight a) (w : Fin a → ℤ) : Prop :=
  ∃ i : Fin a, i.val + 1 = a - zeroLength α ∧ α i = 1 ∧ w = minusculeShift α (.inr i)

theorem exists_raiseTail (hε : ε ≤ 1) (ha : Antitone α) (h : 0 < 2 * zeroLength α + ε) :
    ∃ w, RaiseTail ε α w := by
  have hz : zeroLength α ≤ a := SectionFive.zeroLength_le α
  by_cases he : zeroLength α = 0
  · exact ⟨_, Or.inr ⟨by omega, he, rfl⟩⟩
  let i : Fin a := ⟨a - zeroLength α, by omega⟩
  exact ⟨_, Or.inl ⟨i, rfl, (SectionFive.zero_iff_tail ha i).mpr le_rfl, Or.inl rfl⟩⟩

theorem RaiseTail.vector (h : RaiseTail ε α w) (ha : Antitone α) : VectorNeighbor ε α w := by
  rcases h with ⟨i, hi, hz, hsign⟩ | ⟨he, hz, rfl⟩
  · have hf : RaiseFree α i := by
      intro j hj
      rw [hz]
      by_contra! hn
      have := (SectionFive.zero_iff_tail ha j).mp (Nat.eq_zero_of_le_zero hn)
      change a - zeroLength α ≤ j.val at this
      omega
    rcases hsign with rfl | ⟨he, hend, rfl⟩
    · exact hf.vector ha
    refine Or.inl ⟨⟨_, rfl⟩, ?_, fun h ↦ by omega⟩
    intro j k hjk
    have hji : j ≠ i := by omega
    simp only [minusculeShift, Sum.elim_inr, if_neg hji, add_zero]
    by_cases hk : k = i
    · subst k
      have := hf j hjk
      rw [if_pos rfl, hz]
      norm_num
      omega
    rw [if_neg hk, add_zero, abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast ha hjk.le
  refine Or.inr ⟨he, fun i ↦ ?_, rfl⟩
  by_contra! hn
  have := (SectionFive.zero_iff_tail ha i).mp (Nat.eq_zero_of_le_zero hn)
  change a - zeroLength α ≤ i.val at this
  omega

theorem LowerOne.vector (h : LowerOne α w) (ha : Antitone α) : VectorNeighbor ε α w := by
  obtain ⟨i, hi, ho, rfl⟩ := h
  have hf : LowerFree α i := by
    refine ⟨by omega, fun j hj ↦ ?_⟩
    rw [(SectionFive.zero_iff_tail ha j).mpr (show a - zeroLength α ≤ j.val by omega), ho]
    decide
  exact hf.vector ha

namespace IntegralDatum
variable {R : IntegralDatum} {lam : Weight s}

theorem HasShape.exists_lowerOne (hs : s ≤ b) (shape : R.HasShape (tailWeight β hs) u ε δ)
    (hz : zeroLength (tailWeight β hs) = zeroLength β)
    (hj : 0 < R.odd.card) : ∃ w, LowerOne β w := by
  have hl := shape.length
  have hr : R.r < R.height := by unfold height; omega
  let i : Fin s := ⟨R.height - 1, by omega⟩
  have he := shape.ones i (by dsimp [i]; omega) (by dsimp [i]; omega)
  let j := tailIndex hs i
  refine ⟨_, j, ?_, he, rfl⟩
  change b - s + (R.height - 1) + 1 = b - zeroLength β
  omega

end IntegralDatum
end ClassicalFPP.SectionSix
