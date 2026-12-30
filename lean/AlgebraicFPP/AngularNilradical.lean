import AlgebraicFPP.AngularOrdering

/-! Nilradicals on a line crossing the reflecting hyperplanes one at a time. -/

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

def space (a : Dual ℂ C.h) : Submodule ℂ g :=
  (rootSpace C.h (a : C.h → ℂ)).toSubmodule

def positive (T : C.h) : Submodule ℂ g :=
  (positiveRootSubalgebra C.h T).toSubmodule

theorem positive_eq (T : C.h) :
    positive C T = ⨆ a : Dual ℂ C.h, ⨆ _ : 0 < (a T).re, space C a := by
  simp only [positive, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule, space]

theorem space_le_positive (T : C.h) {a : Dual ℂ C.h} (h : 0 < (a T).re) :
    space C a ≤ positive C T := by
  rw [positive_eq]
  exact le_iSup_of_le a (le_iSup_of_le h le_rfl)

/-- Each nonzero weight with a nonzero root vector occurs in the
positive list, up to sign. -/
theorem signed_root {a : Dual ℂ C.h} (ha : a ≠ 0) (x : g)
    (hx : x ∈ space C a) (hn : x ≠ 0) :
    ∃ i : Pos C, a = root C i ∨ a = -root C i := by
  have hw : genWeightSpace g (a : C.h → ℂ) ≠ ⊥ := by
    intro h
    change x ∈ genWeightSpace g (a : C.h → ℂ) at hx
    rw [h, LieSubmodule.mem_bot] at hx
    exact hn hx
  have hz : ¬ (⟨(a : C.h → ℂ),hw⟩ : Weight ℂ C.h g).IsZero := by
    intro h
    exact ha (LinearMap.ext (fun T ↦ congrFun h T))
  let i : C.h.root := ⟨⟨_,hw⟩, by simpa [LieSubalgebra.root] using hz⟩
  have hi : C.rootSystem.root i = a := LinearMap.ext (fun _ ↦ rfl)
  rcases lt_or_gt_of_ne (C.regular i) with h | h
  · let j := C.rootSystem.reflectionPerm i i
    have he : C.rootSystem.root j = -a := by
      rw [show j = C.rootSystem.reflectionPerm i i from rfl, C.rootSystem.root_reflectionPerm,
        C.rootSystem.reflection_apply_self, hi]
    have hj : 0 < (j.val C.positiveElement).re := by
      change 0 < (C.rootSystem.root j C.positiveElement).re
      rw [he, LinearMap.neg_apply, Complex.neg_re, neg_pos]
      exact h
    exact ⟨⟨j,hj⟩, Or.inr ((neg_neg a).symm.trans (congrArg Neg.neg he.symm))⟩
  · exact ⟨⟨i,h⟩, Or.inl hi.symm⟩

/-- The signs of the roots after the specified crossings. -/
def signed (S : Finset (Pos C)) (i : Pos C) : Dual ℂ C.h :=
  if i ∈ S then -root C i else root C i

def nil (S : Finset (Pos C)) : Submodule ℂ g := ⨆ i, space C (signed C S i)

theorem positive_le_nil (S : Finset (Pos C)) (T : C.h)
    (h : ∀ i, 0 ≤ (signed C S i T).re) : positive C T ≤ nil C S := by
  rw [positive_eq]
  refine iSup_le fun a ↦ iSup_le fun ha x hx ↦ ?_
  by_cases hn : x = 0
  · exact hn.symm ▸ Submodule.zero_mem _
  have h₀ : a ≠ 0 := by
    intro he
    rw [he, LinearMap.zero_apply, Complex.zero_re] at ha
    exact lt_irrefl _ ha
  obtain ⟨i,hi⟩ := signed_root C h₀ x hx hn
  have hs : a = signed C S i ∨ a = -(signed C S i) := by
    unfold signed
    split
    · rw [neg_neg]; exact hi.symm
    · exact hi
  have he := hs.resolve_right fun he ↦ by
    rw [he, LinearMap.neg_apply, Complex.neg_re, neg_pos] at ha
    exact (not_lt.mpr (h i)) ha
  rw [he] at hx
  exact (le_iSup (fun i ↦ space C (signed C S i)) i) hx

theorem nil_of_sign (S : Finset (Pos C)) (T : C.h)
    (h : ∀ i, 0 < (signed C S i T).re) : nil C S = positive C T :=
  le_antisymm (iSup_le fun i ↦ space_le_positive C T (h i))
    (positive_le_nil C S T (fun i ↦ (h i).le))

theorem nil_empty : nil C ∅ = positive C C.positiveElement := by
  apply nil_of_sign
  intro i
  simpa only [signed, Finset.notMem_empty, if_false] using root_pos C i

theorem nil_univ : nil C Finset.univ = positive C (-C.positiveElement) := by
  apply nil_of_sign
  intro i
  simpa only [signed, Finset.mem_univ, if_true, LinearMap.neg_apply, map_neg,
    neg_neg] using root_pos C i

/-- At a simple crossing exactly one root space is omitted by the
strict inequality defining the common nilradical. -/
theorem nil_split (S : Finset (Pos C)) (T : C.h) (i : Pos C)
    (hi : (root C i T).re = 0)
    (h : ∀ j, j ≠ i → 0 < (signed C S j T).re) :
    nil C S = positive C T ⊔ space C (signed C S i) := by
  apply le_antisymm
  · refine iSup_le fun j ↦ ?_
    by_cases hji : j = i
    · subst j
      exact le_sup_right
    · exact (space_le_positive C T (h j hji)).trans le_sup_left
  · refine sup_le (positive_le_nil C S T ?_) (le_iSup (fun j ↦ space C (signed C S j)) i)
    intro j
    by_cases hji : j = i
    · subst j
      unfold signed
      split <;> simp [hi]
    exact (h j hji).le

theorem lie_positive_of_zero {T : C.h} {a : Dual ℂ C.h} {x : g}
    (ha : (a T).re = 0) (hx : x ∈ space C a) (Y : g) (hy : Y ∈ positive C T) :
    ⁅x,Y⁆ ∈ positive C T := by
  rw [positive_eq] at hy
  induction hy using Submodule.iSup_induction' with
  | zero => rw [lie_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [lie_add]; exact Submodule.add_mem _ h k
  | mem b y hy =>
    induction hy using Submodule.iSup_induction' with
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h k => rw [lie_add]; exact Submodule.add_mem _ h k
    | mem hb z hz =>
      have h : 0 < ((a + b) T).re := by
        rw [LinearMap.add_apply, Complex.add_re, ha, zero_add]
        exact hb
      apply space_le_positive C T h
      exact lie_mem_genWeightSpace_of_mem_genWeightSpace
        (show x ∈ rootSpace C.h (a : C.h → ℂ) from hx)
        (show z ∈ genWeightSpace g (b : C.h → ℂ) from hz)

end ClassicalFPP.OrdinaryInduction.Angular
