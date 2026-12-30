import AlgebraicFPP.Symplectic.RowPhase
import AlgebraicFPP.Symplectic.PositiveMultiplicities
import ClassicalFPP.SectionFiveProjection
import Mathlib.Data.Finset.Max

/-! The extreme sites of an interval with constant content. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SectionFive
namespace Rows

variable {p q : ℕ} {α : Weight p} {β : Weight q}

open SymplecticSum

def atRow (α : Weight p) (β : Weight q) (i : Fin p) :=
  content (sites α β) (site α i)

structure Interval (S : Multiset ℕ) (x : ℝ) (l u : ℕ) : Prop where
  left : l ∈ S
  right : u ∈ S
  left_value : content S l = x
  right_value : content S u = x
  least : ∀ b ∈ S, content S b = x → l ≤ b
  greatest : ∀ b ∈ S, content S b = x → b ≤ u

theorem interval {S : Multiset ℕ} {b : ℕ} (hb : b ∈ S) :
    ∃ l u, Interval S (content S b) l u := by
  let A := S.toFinset.filter (fun d ↦ content S d = content S b)
  have ha (d : ℕ) : d ∈ A ↔ d ∈ S ∧ content S d = content S b := by simp [A]
  have hn : A.Nonempty := ⟨b,(ha b).mpr ⟨hb,rfl⟩⟩
  have hl := (ha _).mp (A.min'_mem hn)
  have hu := (ha _).mp (A.max'_mem hn)
  exact ⟨_,_,hl.1,hu.1,hl.2,hu.2,fun d hd he ↦ A.min'_le d ((ha d).mpr ⟨hd,he⟩),
    fun d hd he ↦ A.le_max' d ((ha d).mpr ⟨hd,he⟩)⟩

theorem below_filter (α : Weight p) (b : ℕ) :
    below α b = (Finset.univ.filter (fun i ↦ site α i < b)).card := by
  rw [below,rowSites,Multiset.filter_map,Multiset.card_map]
  rfl

variable {x : ℝ} {l u : ℕ} (hα : Antitone α) (hβ : Antitone β)
  (h : Interval (sites α β) x l u)

include hα hβ h in
theorem below_first : below α l = lower (atRow α β) x := by
  rw [below_filter,lower]
  apply congrArg Finset.card
  apply Finset.ext
  intro i
  rw [Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  change site α i < l ↔ content (sites α β) (site α i) < x
  have hs := content_monotone_on_sites hα hβ
  have hm := mem_pair α β i
  constructor
  · intro hi
    exact lt_of_le_of_ne ((hs hm h.left hi.le).trans h.left_value.le)
      (fun he ↦ hi.not_ge (h.least _ hm he))
  · intro hi
    exact lt_of_not_ge fun hn ↦ hi.not_ge (h.left_value.symm.le.trans (hs h.left hm hn))

include hα hβ h in
theorem through_last :
    below α u + (rowSites α).count u = lower (atRow α β) x + equal (atRow α β) x := by
  rw [← below_succ,below_filter,lower,equal,← Finset.card_union_of_disjoint]
  · apply congrArg Finset.card
    apply Finset.ext
    intro i
    rw [Finset.mem_union,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,Nat.lt_succ_iff,← le_iff_lt_or_eq]
    change site α i ≤ u ↔ content (sites α β) (site α i) ≤ x
    have hs := content_monotone_on_sites hα hβ
    have hm := mem_pair α β i
    constructor
    · exact fun hi ↦ (hs hm h.right hi).trans h.right_value.le
    · intro hi
      rcases hi.eq_or_lt with he | hlt
      · exact h.greatest _ hm he
      · exact le_of_not_gt fun hn ↦
          hlt.not_ge (h.right_value.symm.le.trans (hs h.right hm hn.le))
  · exact Finset.disjoint_left.mpr fun _ hi hj ↦
      (Finset.mem_filter.mp hi).2.ne (Finset.mem_filter.mp hj).2

end Rows
end ClassicalFPP.SectionFive
