import SharedGK.Modules.Basic
import AlgebraicFPP.SpinPlaneCoordinates

/-! The coarsening of the content grading at the cut of Lemma 7.3. -/
noncomputable section
open ClassicalFPP.SectionSix
open scoped Classical
set_option autoImplicit false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
variable {a b : ℕ} {α : Weight a} {β : Weight b}

def mixedSite (α : Weight a) (β : Weight b) : Fin a ⊕ Fin b → ℕ :=
  Sum.elim (site α 0) (site β 1)

theorem mixedSite_mem (i : Fin a ⊕ Fin b) :
    mixedSite α β i ∈ diagram α β := by
  rcases i with i|i
  · exact Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr
      ⟨i,Finset.mem_val.mpr (Finset.mem_univ i),rfl⟩))
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr
    ⟨i,Finset.mem_val.mpr (Finset.mem_univ i),rfl⟩))

theorem mixedSite_content (i : Fin a ⊕ Fin b) :
    contents α β 0 1 (.inl i) = content (diagram α β) 0 (mixedSite α β i) := by
  rcases i with i|i
  · simp only [contents,spinContent,rowContent,Sum.elim_inl,diagram,mixedSite,sites_swap α β
      (ε := 0) (δ := 1)]
    norm_num
  simp only [contents,spinContent,rowContent,Sum.elim_inl,Sum.elim_inr,diagram,mixedSite]
  norm_num

namespace Cut
variable (C : Cut α β)
include C in
theorem right_iff (i : Fin b) :
    site β 1 i < 2 * zeroLength β + 1 ↔ b - zeroLength β ≤ i.val := by
  have hi := SectionFive.zero_iff_tail C.odd i
  change β i = 0 ↔ b - zeroLength β ≤ i.val at hi
  have hb : zeroLength β ≤ b := SectionFive.zeroLength_le _
  unfold site
  omega

def positivePart (α : Weight a) (β : Weight b) (x : ℝ) :=
  if 0 < x ∧ ∀ B ∈ retainedSites β α 1 0, content (diagram α β) 0 B < x then x else 0

def collapse (α : Weight a) (β : Weight b) (x : ℝ) :=
  positivePart α β x - positivePart α β (-x)

theorem positivePart_mono : Monotone (positivePart α β) := by
  intro x y hxy
  unfold positivePart
  split_ifs with hx hy hy
  · exact hxy
  · exact (hy ⟨hx.1.trans_le hxy,fun i hi ↦ (hx.2 i hi).trans_le hxy⟩).elim
  · exact hy.1.le
  exact le_rfl

theorem collapse_mono : Monotone (collapse α β) :=
  fun _ _ h ↦ sub_le_sub (positivePart_mono h) (positivePart_mono (neg_le_neg h))

theorem collapse_neg (x : ℝ) : collapse α β (-x) = -collapse α β x := by
  rw [collapse,collapse,neg_neg,neg_sub]

include C in
theorem collapse_site (i : Fin a ⊕ Fin b) :
    collapse α β (contents α β 0 1 (.inl i)) =
      if mixedSite α β i < 2 * zeroLength β + 1 then 0 else contents α β 0 1 (.inl i) := by
  let X := mixedSite α β i
  have hX : X ∈ sites β α 1 0 := mixedSite_mem i
  have h := content_nonneg (diagram α β) 0 X
  have hn : positivePart α β (-content (diagram α β) 0 (mixedSite α β i)) = 0 :=
    if_neg (fun g ↦ (not_lt_of_ge (neg_nonpos.mpr h)) g.1)
  rw [mixedSite_content,collapse,hn,sub_zero,positivePart]
  by_cases h₂ : X < 2 * zeroLength β + 1
  · rw [if_pos h₂, if_neg (fun g ↦ (lt_irrefl _ (g.2 X (Multiset.mem_filter.mpr ⟨hX,h₂⟩))))]
  rw [if_neg h₂]
  by_cases hx : 0 < content (diagram α β) 0 X
  · rw [if_pos ⟨hx,fun B hB ↦ C.separated hB (Multiset.mem_filter.mpr ⟨hX,h₂⟩)⟩]
  rw [if_neg (fun g ↦ hx g.1)]
  exact le_antisymm h (not_lt.mp hx)

#print axioms collapse_site
end Cut
end ClassicalFPP.SectionSeven
