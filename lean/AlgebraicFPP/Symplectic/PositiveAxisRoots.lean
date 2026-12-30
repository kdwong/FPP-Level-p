import ClassicalFPP.SectionFourSymplecticCoroots
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The roots of type C contributing at one diagonal coordinate of
the trace of a positive grading. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2400

namespace ClassicalFPP.SymplecticSum
open SectionFour
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  (e : I → V) (x a : V →ₗ[ℂ] ℂ)
  (i : I) (hx : ∀ j, x (e j) = if j = i then 1 else 0)
  (hp : ∀ j, 0 < (a (e j)).re)

def outgoing (i : I) := (Finset.univ.erase i).image (fun j ↦ e i - e j)
def incoming (i : I) := (Finset.univ.erase i).image (fun j ↦ e j - e i)
def plus (i : I) := Finset.univ.image (fun j ↦ e i + e j)
def incident (i : I) := (outgoing e i ∪ incoming e i) ∪ plus e i

theorem incident_mem {v : V} (hv : v ∈ incident e i) : v ∈ symplecticCoordinateRoots e := by
  rcases Finset.mem_union.mp hv with h|h
  · rcases Finset.mem_union.mp h with h|h
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact ⟨.inl i,.inl j,fun he ↦ (Finset.mem_erase.mp hj).1 (Sum.inl.inj he.symm),rfl⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact ⟨.inl j,.inl i,fun he ↦ (Finset.mem_erase.mp hj).1 (Sum.inl.inj he),rfl⟩
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨.inl i,.inr j,by simp,by simp [signedCoordinateVector]⟩

include hx in
theorem outgoing_value {v : V} (hv : v ∈ outgoing e i) : x v = 1 := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
  simp [hx,(Finset.mem_erase.mp hj).1]

include hx in
theorem incoming_value {v : V} (hv : v ∈ incoming e i) : x v = -1 := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
  simp [hx,(Finset.mem_erase.mp hj).1]

include hx in
theorem disjoint_differences : Disjoint (outgoing e i) (incoming e i) := by
  refine Finset.disjoint_left.mpr fun v h k ↦ ?_
  have he := (outgoing_value e x i hx h).symm.trans (incoming_value e x i hx k)
  norm_num at he

include hx hp in
theorem disjoint_plus : Disjoint (outgoing e i ∪ incoming e i) (plus e i) := by
  refine Finset.disjoint_left.mpr fun v h hv ↦ ?_
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
    have h' := congrArg (fun w ↦ (a w).re) he
    simp only [map_sub,map_add,Complex.sub_re,Complex.add_re] at h'
    linarith [hp k,hp j]
  have he := incoming_value e x i hx h
  rw [map_add,hx,hx] at he
  split_ifs at he <;> norm_num at he

private theorem difference_mem (j k : I) (hne : j ≠ k) (h : j = i ∨ k = i) :
    e j - e k ∈ incident e i := by
  apply Finset.mem_union_left
  rcases h with rfl|rfl
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨k,Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩,rfl⟩)
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨j,Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩,rfl⟩)

include hx hp in
theorem incident_of_nonzero {v : V} (hv : v ∈ symplecticCoordinateRoots e)
    (ha : 0 < (a v).re) (h : x v ≠ 0) : v ∈ incident e i := by
  have hd (j k : I) (hn : j ≠ k) (hh : x (e j - e k) ≠ 0) :
      e j - e k ∈ incident e i := by
    apply difference_mem _ _ _ _ hn
    by_contra! hn'
    exact hh (by simp [hx,hn'.1,hn'.2])
  obtain ⟨j,k,hne,rfl⟩ := hv
  cases j with
  | inl j =>
    cases k with
    | inl k => exact hd j k (fun he ↦ hne (congrArg Sum.inl he)) h
    | inr k =>
      change e j - -e k ∈ incident e i
      rw [sub_neg_eq_add]
      apply Finset.mem_union_right
      by_cases hj : j = i
      · exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,by rw [hj]⟩
      have hk : k = i := by
        by_contra hn
        exact h (by simp [signedCoordinateVector,hx,hj,hn])
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by rw [hk,add_comm]⟩
  | inr j =>
    cases k with
    | inl k =>
      change 0 < (a (-e j - e k)).re at ha
      rw [map_sub,map_neg,Complex.sub_re,Complex.neg_re] at ha
      exact (not_lt_of_ge (sub_nonpos.mpr ((neg_nonpos.mpr (hp j).le).trans (hp k).le)) ha).elim
    | inr k =>
      change x (-e j - -e k) ≠ 0 at h
      change -e j - -e k ∈ incident e i
      rw [neg_sub_neg] at h ⊢
      exact hd k j (fun he ↦ hne (congrArg Sum.inr he.symm)) h

end ClassicalFPP.SymplecticSum
