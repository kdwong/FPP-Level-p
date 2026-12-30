import AlgebraicFPP.SpinTailCounting
import ClassicalFPP.SectionSixRetainedCoordinates

/-! The complete blocks at the mixed spin cut, with their multiplicities. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2600

namespace ClassicalFPP.SectionSeven.Cut

variable {a b : ℕ} {α : Weight a} {β : Weight b} (C : Cut α β)

local notation "r" => rank α β
local notation "u" => zeroLength β
local notation "m" => multiplicity α β
local notation "c" => contents α β 0 1
local notation "ι" => {i // Retained α β i}

private def cutIndex : Fin (r) ⊕ Fin (u) ↪ FullIndex a b 0 1 where
  toFun i := (tailCoordinates (ε := 0) (δ := 1) C.size (SectionFive.zeroLength_le β)) (.inl i)
  inj' := fun _ _ h ↦ Sum.inl.inj
    ((tailCoordinates (ε := 0) (δ := 1) C.size (SectionFive.zeroLength_le β)).injective h)

private theorem retained_index (i : Fin (r) ⊕ Fin (u)) :
    Retained α β (C.cutIndex i) := by
  rcases i with i | i
  · exact ⟨site α 0 (tailIndex C.size i), Multiset.mem_filter.mpr
      ⟨by rw [sites_swap]; exact site_mem_sites α β _, C.retained i⟩,even_content _⟩
  · let j := tailIndex (SectionFive.zeroLength_le β) i
    have hj : β j = 0 := (SectionFive.zero_iff_tail C.odd j).mpr (Nat.le_add_right _ _)
    exact ⟨site β 1 j,C.half_retained hj,odd_content _⟩

include C in
private theorem below {X : ℕ} (hX : X ∈ diagram α β)
    {i} (hi : Retained α β i) (he : (c) i = content (diagram α β) 0 X) :
    X < 2 * (u) + 1 := by
  obtain ⟨B,hB,h⟩ := hi
  by_contra hn
  exact (C.separated hB (Multiset.mem_filter.mpr ⟨hX,hn⟩)).ne (h.symm.trans he)

private theorem retained_onto (i : FullIndex a b 0 1) (hi : Retained α β i) :
    ∃ j, C.cutIndex j = i := by
  rcases i with (i | i) | ⟨i,_⟩
  · have hm : site α 0 i ∈ diagram α β := by
      unfold diagram
      rw [sites_swap]
      exact site_mem_sites α β _
    have h := (C.index_iff i).mp (Nat.lt_succ_iff.mp (C.below hm hi (even_content i)))
    let j : Fin (r) := ⟨i.val - (a - (r)), by omega⟩
    have he : tailIndex C.size j = i :=
      Fin.ext (by change a - (r) + (i.val - (a - (r))) = i.val; omega)
    exact ⟨.inl j,congrArg (fun k ↦ Sum.inl (Sum.inl k)) he⟩
  · have hm : site β 1 i ∈ diagram α β := site_mem_sites β α _
    have h := C.below hm hi (odd_content i)
    have ht : b - (u) ≤ i.val := by unfold site at h; omega
    let j : Fin (u) := ⟨i.val - (b - (u)), by omega⟩
    have he : tailIndex (SectionFive.zeroLength_le β) j = i :=
      Fin.ext (by change b - (u) + (i.val - (b - (u))) = i.val; omega)
    exact ⟨.inr j,congrArg (fun k ↦ Sum.inl (Sum.inr k)) he⟩
  · exact Fin.elim0 i

/-- The retained subset consists of the two actual tails, with no
partial block and no additional Cartan coordinate. -/
def retainedEquiv : Fin (r) ⊕ Fin (u) ≃ (ι) :=
  Equiv.ofBijective (fun i ↦ ⟨C.cutIndex i,C.retained_index i⟩)
    ⟨fun _ _ h ↦ C.cutIndex.injective (congrArg Subtype.val h),
      fun i ↦ (C.retained_onto i.val i.property).imp fun _ h ↦ Subtype.ext h⟩

/-- Each plane contributes two copies of its centre. The unmatched
string contributes one copy of each integer from one to m. -/
theorem retained_contents_sum (f : ℝ → ℕ) :
    (∑ j : (ι), f ((c) j.val)) =
      (∑ i, f (centre (C.degree i))) + (∑ i, f (centre (C.degree i))) +
        ∑ j : Fin (m), f (j.val + (1 : ℝ)) := by
  rw [← Equiv.sum_comp C.retainedEquiv (fun j ↦ f ((c) j.val)), Fintype.sum_sum_type]
  change (∑ i : Fin (r), f (spinContent α β 0 1 (tailIndex C.size i))) +
    (∑ i : Fin (u), f (spinContent β α 1 0 (tailIndex (SectionFive.zeroLength_le β) i))) = _
  simp only [C.degree_content, C.odd_tail_sum f, add_assoc]

end ClassicalFPP.SectionSeven.Cut
