import ClassicalFPP.SectionFiveContents
import Mathlib.Tactic.Ring

/-! The contribution of one row to a quaternionic content. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SectionFive
namespace Rows

variable {p q : ℕ} {α : Weight p} {β : Weight q}

def below (α : Weight p) (b : ℕ) := ((rowSites α).filter (· < b)).card

def phase (α : Weight p) (b : ℕ) : ℝ :=
  b - 2 * (below α b : ℝ) - (rowSites α).count b

theorem mem (α : Weight p) (i : Fin p) : site α i ∈ rowSites α :=
  Multiset.mem_map.mpr ⟨i,Finset.mem_val.mpr (Finset.mem_univ _),rfl⟩

theorem mem_pair (α : Weight p) (β : Weight q) (i : Fin p) : site α i ∈ sites α β :=
  Multiset.mem_add.mpr (.inl (mem α i))

theorem swap (α : Weight p) (β : Weight q) : sites β α = sites α β :=
  add_comm _ _

theorem below_succ (α : Weight p) (b : ℕ) :
    below α (b+1) = below α b + (rowSites α).count b := by
  unfold below
  generalize rowSites α = M
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a M ih =>
    rw [Multiset.filter_cons, Multiset.filter_cons, Multiset.card_add, Multiset.card_add, ih]
    rcases lt_trichotomy a b with h | h | h
    · have he := show a < b + 1 by omega
      simp [h,h.le,he,Multiset.count_cons,h.ne,h.ne',add_comm,add_left_comm,add_assoc]
    · subst a
      simp [Multiset.count_cons,add_assoc,add_comm,add_left_comm]
    · have he := show ¬ a < b + 1 by omega
      simp [not_lt.mpr h.le,not_le.mpr h,he,Multiset.count_cons,h.ne,h.ne']

theorem adjacent (hα : Antitone α) (b : ℕ) :
    (rowSites α).count b + (rowSites α).count (b+1) ≤ 1 := by
  have ha := row_count_le_one hα b
  have hb := row_count_le_one hα (b+1)
  by_contra hn
  have h₁ := Multiset.one_le_count_iff_mem.mp (show 1 ≤ (rowSites α).count b by omega)
  have h₂ := Multiset.one_le_count_iff_mem.mp (show 1 ≤ (rowSites α).count (b+1) by omega)
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp h₁
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp h₂
  rcases lt_trichotomy i j with h | rfl | h
  · have := site_spacing hα h
    omega
  · omega
  · have := site_spacing hα h
    omega

theorem phase_monotone (hα : Antitone α) : Monotone (phase α) := by
  apply monotone_nat_of_le_succ
  intro b
  have h : ((rowSites α).count b : ℝ) + (rowSites α).count (b+1) ≤ 1 := by
    exact_mod_cast adjacent hα b
  rw [phase,phase,below_succ,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [h]

theorem phase_site (hα : Antitone α) (i : Fin p) :
    phase α (site α i) = (α i : ℝ) + 1 := by
  have hc := le_antisymm (row_count_le_one hα (site α i))
    (Multiset.one_le_count_iff_mem.mpr (mem α i))
  have h : site α i = α i + 2 * (p - (i.val+1)) + 2 := by
    have := i.isLt
    unfold site
    omega
  rw [phase,hc,below,row_below_at_index hα,h]
  push_cast
  ring

theorem phase_add {b : ℕ} (h : b ∈ sites α β) :
    phase α b + phase β b = 2 * content (sites α β) b + 1 := by
  rw [content,Nat.cast_sub (Multiset.one_le_count_iff_mem.mpr h),sites,
    Multiset.filter_add,Multiset.card_add,Multiset.count_add,phase,phase,below,below]
  push_cast
  ring

theorem phase_eq (hα : Antitone α) (hβ : Antitone β) {b d : ℕ}
    (hb : b ∈ sites α β) (hd : d ∈ sites α β)
    (h : content (sites α β) b = content (sites α β) d) :
    phase α b = phase α d := by
  have h₁ := phase_add hb
  have h₂ := phase_add hd
  rcases le_total b d with hbd | hdb
  · linarith only [h₁,h₂,h,phase_monotone hα hbd,phase_monotone hβ hbd]
  · linarith only [h₁,h₂,h,phase_monotone hα hdb,phase_monotone hβ hdb]

end Rows
end ClassicalFPP.SectionFive
