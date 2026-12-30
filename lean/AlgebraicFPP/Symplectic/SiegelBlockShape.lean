import AlgebraicFPP.Symplectic.SiegelBlockCentre
import AlgebraicFPP.Symplectic.RowSlots
import ClassicalFPP.SectionFiveQuaternionicContentOrder

/-! Block orientations determined by the two compact rows. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFive
namespace SiegelBlocks

open SymplecticSum Rows
variable {p q : ℕ} {α : Weight p} {β : Weight q}

private theorem size_and_offset (r s a b : ℕ) (x : ℝ)
    (hx : x = (r : ℝ) - s + b - a) (ha : a ≤ 1) (hb : b ≤ 1)
    (hz : r ≠ s → x = 0) :
    (r = s ∧ (x = 0 ∨ x = 1 ∨ x = -1)) ∨
    ((r + 1 = s ∨ s + 1 = r) ∧ x = 0) := by
  by_cases e : r = s
  · refine Or.inl ⟨e,?_⟩
    subst s
    interval_cases a <;> interval_cases b <;> norm_num at hx <;> simp [hx]
  · have h := hz e
    have he : r + b = s + a := by
      have he' : (r : ℝ) + b = (s : ℝ) + a := by linarith
      exact_mod_cast he'
    exact Or.inr ⟨by omega,h⟩

theorem shape (ha : Antitone α) (hb : Antitone β) {b : ℕ} (hm : b ∈ sites α β)
    {x : ℝ} (hx : content (sites α β) b = x) :
    let r := equal (atRow α β) x
    let s := equal (atRow β α) x
    let y := deviation α β x b
    (r = s ∧ (y = 0 ∨ y = 1 ∨ y = -1)) ∨
      ((r + 1 = s ∨ s + 1 = r) ∧ y = 0) := by
  obtain ⟨l,u,hi⟩ := interval hm
  rw [hx] at hi
  have hj := hi
  rw [← swap α β] at hj
  refine size_and_offset _ _ _ _ _ ?_ (row_count_le_one ha l) (row_count_le_one hb l)
    (deviation_zero ha hb hm hx)
  rw [deviation_eq ha hb hm hi.left (hx.trans hi.left_value.symm),deviation,
    phase,phase,below_first ha hb hi,below_first hb ha hj]
  ring

theorem integral_double {b : ℕ} {x : ℝ} (h : content (sites α β) b = x) :
    ∃ m : ℤ, (m : ℝ) / 2 = x + offset p q := by
  let S := sites α β
  refine ⟨2 * ((b : ℤ) - 1 - (S.filter (· < b)).card) - ((S.count b - 1 : ℕ) : ℤ) +
    (p : ℤ) + q + 1,?_⟩
  rw [← h,content,offset]
  simp only [S, Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,
    Int.cast_ofNat]
  ring

theorem on_row {x : ℝ} (h : x ∈ Set.range (quaternionicContentCoordinates α β)) :
    (∃ b ∈ sites α β, content (sites α β) b = x) ∧
      0 < equal (atRow α β) x + equal (atRow β α) x := by
  obtain ⟨i,rfl⟩ := h
  rcases i with i|i
  · refine ⟨⟨_,mem_pair α β i,rfl⟩,Nat.lt_of_lt_of_le ?_ (Nat.le_add_right _ _)⟩
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  · have hm := mem_pair β α i
    rw [swap α β] at hm
    refine ⟨⟨_,hm,rfl⟩,Nat.lt_of_lt_of_le ?_ (Nat.le_add_left _ _)⟩
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(labels_right α β i).symm⟩⟩

end SiegelBlocks
end ClassicalFPP.SectionFive
