import SharedGK.Modules.Basic
import AlgebraicFPP.AngularCrossings

/-! Positive systems on one Cartan and their half sums. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

namespace ClassicalFPP.OrdinaryInduction.Angular
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)

/-- The same Cartan with a new regular grading element. -/
def reorient (U : C.h) (hu : ∀ j : C.h.root, (j.val U).re ≠ 0) : PositiveCartan g where
  h := C.h
  positiveElement := U
  regular := hu

def inversions (U : C.h) : Finset (Pos C) :=
  Finset.univ.filter fun i ↦ (root C i U).re < 0

theorem positive_signed (U : C.h) (hu : ∀ j : C.h.root, (j.val U).re ≠ 0) (i : Pos C) :
    0 < (signed C (inversions C U) i U).re := by
  have h : (root C i U).re ≠ 0 := hu i.val
  rw [signed]
  rcases lt_or_gt_of_ne h with he | he
  · have hi : i ∈ inversions C U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩
    rw [if_pos hi,
      LinearMap.neg_apply, Complex.neg_re, neg_pos]
    exact he
  · have hi : i ∉ inversions C U := fun hi ↦ (not_lt.mpr he.le) (Finset.mem_filter.mp hi).2
    rw [if_neg hi]
    exact he

private theorem no_negative_equality (i j : Pos C) (h : root C i = -root C j) : False := by
  have hi := root_pos C i
  rw [h, LinearMap.neg_apply, Complex.neg_re] at hi
  exact (not_lt.mpr (neg_nonpos.mpr (root_pos C j).le)) hi

theorem signed_injective (S : Finset (Pos C)) : Function.Injective (signed C S) := by
  intro i j h
  unfold signed at h
  split at h <;> split at h
  · exact Subtype.ext (C.rootSystem.root.injective (neg_inj.mp h))
  · exact False.elim (no_negative_equality C j i h.symm)
  · exact False.elim (no_negative_equality C i j h)
  · exact Subtype.ext (C.rootSystem.root.injective h)

private def reverseRoot (j : C.h.root) : C.h.root := C.rootSystem.reflectionPerm j j

private theorem reverseRoot_apply (j : C.h.root) :
    C.rootSystem.root (reverseRoot C j) = -C.rootSystem.root j := by
  rw [reverseRoot, C.rootSystem.root_reflectionPerm, C.rootSystem.reflection_apply_self]

private theorem signed_surjective (U : C.h) (j : C.h.root) (hj : 0 < (j.val U).re) :
    ∃ i : Pos C, signed C (inversions C U) i = C.rootSystem.root j := by
  change 0 < (C.rootSystem.root j U).re at hj
  rcases lt_or_gt_of_ne (C.regular j) with h | h
  · have hh : 0 < ((reverseRoot C j).val C.positiveElement).re := by
      change 0 < (C.rootSystem.root (reverseRoot C j) C.positiveElement).re
      rw [reverseRoot_apply, LinearMap.neg_apply, Complex.neg_re, neg_pos]
      exact h
    let i : Pos C := ⟨reverseRoot C j,hh⟩
    have he : root C i = -C.rootSystem.root j := reverseRoot_apply C j
    have hi : i ∈ inversions C U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [he, LinearMap.neg_apply, Complex.neg_re, neg_neg_iff_pos]
      exact hj
    exact ⟨i, by rw [signed,if_pos hi,he,neg_neg]⟩
  · let i : Pos C := ⟨j,h⟩
    have hi : i ∉ inversions C U := fun hi ↦ (not_lt.mpr hj.le) (Finset.mem_filter.mp hi).2
    exact ⟨i, by rw [signed,if_neg hi]; rfl⟩

private theorem sum_signed (S : Finset (Pos C)) :
    (∑ i : Pos C, signed C S i) =
    (∑ i : Pos C, root C i) - (2 : ℂ) • ∑ i ∈ S, root C i := by
  have h (i : Pos C) : signed C S i =
      root C i - (2 : ℂ) • (if i ∈ S then root C i else 0) := by
    by_cases hi : i ∈ S
    · rw [signed, if_pos hi, if_pos hi]
      module
    · rw [signed, if_neg hi, if_neg hi, smul_zero, sub_zero]
  have hs : Finset.univ.filter (fun i ↦ i ∈ S) = S := by ext; simp
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_filter, hs]

/-- The half sum for the second positive system is obtained by subtracting
the original positive roots which change sign, each with multiplicity one. -/
theorem half_reorient (U : C.h) (hu : ∀ j : C.h.root, (j.val U).re ≠ 0) :
    (reorient C U hu).rho = half C (inversions C U) := by
  let S := inversions C U
  let j (i : Pos C) := if i ∈ S then reverseRoot C i.val else i.val
  have he (i : Pos C) : signed C S i = C.rootSystem.root (j i) := by
    by_cases hi : i ∈ S
    · rw [signed, if_pos hi, show j i = reverseRoot C i.val from if_pos hi, reverseRoot_apply]
      rfl
    · rw [signed, if_neg hi, show j i = i.val from if_neg hi]
      rfl
  let p (a : C.h.root) := 0 < (a.val U).re
  have h : (∑ i : Pos C, signed C S i) = ∑ a ∈ Finset.univ.filter p, C.rootSystem.root a := by
    refine Finset.sum_bij (fun i _ ↦ j i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
      (fun i _ k _ hj ↦ signed_injective C S ((he i).trans
        ((congrArg C.rootSystem.root hj).trans (he k).symm))) (fun a ha ↦ ?_)
      (fun i _ ↦ he i)
    · change 0 < (C.rootSystem.root (j i) U).re
      rw [← he]
      exact positive_signed C U hu i
    · obtain ⟨i,hi⟩ := signed_surjective C U a (Finset.mem_filter.mp ha).2
      exact ⟨i,Finset.mem_univ _,C.rootSystem.root.injective ((he i).symm.trans hi)⟩
  let q (a : C.h.root) := 0 < (a.val C.positiveElement).re
  have hq : (∑ i : Pos C, root C i) = ∑ a ∈ Finset.univ.filter q, C.rootSystem.root a := by
    simpa only [Finset.subtype_univ, root] using
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (fun a ↦ C.rootSystem.root a)
        (p := q))
  change (1/2 : ℂ) • (∑ a ∈ Finset.univ.filter p, C.rootSystem.root a) =
    (1/2 : ℂ) • (∑ a ∈ Finset.univ.filter q, C.rootSystem.root a) - ∑ i ∈ S, root C i
  rw [← h, sum_signed, ← hq]
  module

end ClassicalFPP.OrdinaryInduction.Angular
