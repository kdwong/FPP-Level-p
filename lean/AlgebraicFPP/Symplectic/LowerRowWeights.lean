import AlgebraicFPP.Symplectic.QuaternionicLowerCentre
import AlgebraicFPP.Symplectic.RowTraceWeights

/-! Restriction of the compact character of the inducing module. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClassicalFPP.SectionFive.LowerAxes
open SymplecticSum Rows Contents

private theorem trace_restrict {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {c : I → ℝ} {e : J → I} {S : Set ℝ}
    (he : Function.Injective e) (hS : IsLowerSet S)
    (hsel : ∀ i, c i ∈ S ↔ i ∈ Set.range e) (j : J) :
    traceEntry (c ∘ e) j = traceEntry c (e j) := by
  obtain ⟨hl,hm⟩ := lower_equal he hS hsel j
  rw [traceEntry_count,traceEntry_count,Function.comp_apply,hl,hm]

variable {p q r t : ℕ} {b : Bool} {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}
  {S : Set ℝ}

theorem same_side (he : RowAxes b e) (i k)
    (h : side i = side k) : side (e i) = side (e k) := by
  cases b
  · simp only [RowAxes,Bool.false_eq_true,↓reduceIte] at he
    obtain ⟨a,d,_,_,rfl⟩ := he
    cases i <;> cases k <;> first | rfl | cases h
  · simp only [RowAxes,↓reduceIte] at he
    obtain ⟨a,d,_,_,rfl⟩ := he
    cases i <;> cases k <;> first | rfl | cases h

private theorem rowTrace_restrict {c : Fin p ⊕ Fin q → ℝ}
    (he : RowAxes b e) (hS : IsLowerSet S)
    (hsel : ∀ i, c i ∈ S ↔ i ∈ Set.range e) (j : Fin r ⊕ Fin t) :
    rowTrace (c ∘ e) j = rowTrace c (e j) := by
  cases b
  · simp only [RowAxes,Bool.false_eq_true,↓reduceIte] at he
    obtain ⟨a,d,ha,hd,rfl⟩ := he
    cases j with
    | inl j =>
      refine trace_restrict (c := c ∘ Sum.inl) ha.injective hS ?_ j
      intro i
      simpa [Set.mem_range,Sum.exists] using hsel (.inl i)
    | inr j =>
      refine trace_restrict (c := c ∘ Sum.inr) hd.injective hS ?_ j
      intro i
      simpa [Set.mem_range,Sum.exists] using hsel (.inr i)
  · simp only [RowAxes,↓reduceIte] at he
    obtain ⟨a,d,ha,hd,rfl⟩ := he
    cases j with
    | inl j =>
      refine trace_restrict (c := c ∘ Sum.inr) ha.injective hS ?_ j
      intro i
      simpa [Set.mem_range,Sum.exists] using hsel (.inr i)
    | inr j =>
      refine trace_restrict (c := c ∘ Sum.inl) hd.injective hS ?_ j
      intro i
      simpa [Set.mem_range,Sum.exists] using hsel (.inl i)

theorem row_cast (α : Weight p) (β : Weight q) (i : Fin p ⊕ Fin q) :
    Sum.elim (fun k ↦ (α k : ℂ)) (fun k ↦ (β k : ℂ)) i =
      ((Sum.elim α β i : ℕ) : ℂ) := by cases i <;> rfl

/-- The trace of the nilradical and its compact part restrict individually.
Consequently the character of the retained compact group is unchanged. -/
theorem compact_weight {α : Weight p} {β : Weight q} {γ : Weight r} {η : Weight t}
    (he : RowAxes b e) (hS : IsLowerSet S)
    (hsel : ∀ i, labels α β i ∈ S ↔ i ∈ Set.range e)
    (hw : ∀ i, Sum.elim γ η i = Sum.elim α β (e i))
    (hc : labels γ η = labels α β ∘ e)
    (j : Fin r ⊕ Fin t) :
    compactWeight α β (e j) = compactWeight γ η j := by
  have h := shifted_weight γ η j
  rw [row_cast,hw,hc,trace_restrict he.injective hS hsel,
    rowTrace_restrict he hS hsel] at h
  have k := shifted_weight α β (e j)
  rw [row_cast] at k
  exact add_right_cancel (k.symm.trans h)

end ClassicalFPP.SectionFive.LowerAxes
