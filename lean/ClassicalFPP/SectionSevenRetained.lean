import ClassicalFPP.SectionSevenDatum

/-! The retained union of complete content blocks has exactly
the prescribed tails in the two compact rows. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 440000
namespace ClassicalFPP.SectionSeven

variable {a b : ℕ} {α : Weight a} {β : Weight b}

namespace Cut
variable (C : Cut α β)
include C

theorem retained_at {i : FullIndex a b 0 1} {X : ℕ} (hx : X ∈ diagram α β)
    (hc : contents α β 0 1 i = content (diagram α β) 0 X) :
    Retained α β i ↔ X < 2 * zeroLength β + 1 := by
  constructor
  · rintro ⟨Y,hy,he⟩
    by_contra hn
    have hZ : X ∈ exteriorSites β α 1 0 := Multiset.mem_filter.mpr ⟨hx,hn⟩
    exact (C.separated hy hZ).ne (he.symm.trans hc)
  exact fun h ↦ ⟨X,Multiset.mem_filter.mpr ⟨hx,h⟩,hc⟩

theorem retained_even (i : Fin a) :
    Retained α β (.inl (.inl i)) ↔ a - rank α β ≤ i.val := by
  have hm : site α 0 i ∈ diagram α β := by
    unfold diagram
    rw [sites_swap]
    exact site_mem_sites α β _
  exact (C.retained_at (i := .inl (.inl i)) hm (even_content i)).trans (Nat.lt_succ_iff.trans (C.index_iff i))

theorem retained_odd (j : Fin b) :
    Retained α β (.inl (.inr j)) ↔ β j = 0 := by
  have hm : site β 1 j ∈ diagram α β := site_mem_sites β α j
  rw [C.retained_at (i := .inl (.inr j)) hm (odd_content j)]
  constructor
  · intro h
    apply (SectionFive.zero_iff_tail C.odd j).mpr
    change b - zeroLength β ≤ j.val
    unfold site at h
    omega
  exact fun hz ↦ (Multiset.mem_filter.mp (C.half_retained hz)).2

theorem retained_odd_tail (j : Fin b) :
    Retained α β (.inl (.inr j)) ↔ b - zeroLength β ≤ j.val :=
  (C.retained_odd j).trans (SectionFive.zero_iff_tail C.odd j)

end Cut
end ClassicalFPP.SectionSeven
