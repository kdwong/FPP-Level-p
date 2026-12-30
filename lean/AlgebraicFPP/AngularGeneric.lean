import AlgebraicFPP.AngularFactors
import AlgebraicFPP.RegularParameterLine

/-! Countably many exceptional affine hyperplanes with finitely many normals. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular

set_option autoImplicit false
set_option maxHeartbeats 430000

variable {E : Type} [AddCommGroup E] [Module ℂ E] {p q : E → Prop}

/-- A property holding off countably many parallel translates for
each of finitely many hyperplanes. -/
def Generic (p : E → Prop) : Prop :=
  ∃ S : Set (Module.Dual ℂ E × Set ℂ), S.Finite ∧
    (∀ i ∈ S, i.1 ≠ 0 ∧ i.2.Countable) ∧
    ∀ x, (∀ i ∈ S, i.1 x ∉ i.2) → p x

theorem Generic.all (h : ∀ x, p x) : Generic p :=
  ⟨∅, Set.finite_empty, fun _ he ↦ False.elim he, fun x _ ↦ h x⟩

theorem Generic.mono (h : Generic p) (f : ∀ x, p x → q x) : Generic q := by
  obtain ⟨S,hS,hi,hp⟩ := h
  exact ⟨S,hS,hi, fun x hx ↦ f x (hp x hx)⟩

theorem Generic.and (h : Generic p) (k : Generic q) :
    Generic (fun x ↦ p x ∧ q x) := by
  obtain ⟨S,hS,hi,hp⟩ := h
  obtain ⟨T,hT,hj,hq⟩ := k
  refine ⟨S ∪ T, hS.union hT, fun i h ↦ Or.elim h (hi i) (hj i), fun x hx ↦ ?_⟩
  exact ⟨hp x (fun i h ↦ hx i (Or.inl h)), hq x (fun i h ↦ hx i (Or.inr h))⟩

theorem generic_angular (L : Module.Dual ℂ E) (hL : L ≠ 0) (a : ℂ)
    (D : Set ℂ) (hD : D.Countable) : Generic (fun x ↦ L x + a ∉ exceptional D) := by
  let S := (fun z : ℂ ↦ z-a) '' exceptional D
  refine ⟨{(L,S)}, Set.finite_singleton _, ?_, ?_⟩
  · intro i hi
    obtain rfl := Set.mem_singleton_iff.mp hi
    exact ⟨hL,(exceptional_countable hD).image _⟩
  · intro x hx he
    exact hx (L,S) (Set.mem_singleton _) ⟨L x+a,he,add_sub_cancel_right _ _⟩

theorem Generic.finite_normals (h : Generic p) :
    ∃ (n : ℕ) (F : Fin n → Module.Dual ℂ E) (S : Fin n → Set ℂ),
      (∀ i, F i ≠ 0) ∧ (∀ i, (S i).Countable) ∧
      ∀ x, (∀ i, F i x ∉ S i) → p x := by
  obtain ⟨T,hT,hf,hg⟩ := h
  letI := hT.fintype
  let b := Fintype.equivFin T
  refine ⟨_,fun i ↦ (b.symm i).val.1, fun i ↦ (b.symm i).val.2,
    fun i ↦ (hf _ (b.symm i).property).1, fun i ↦ (hf _ (b.symm i).property).2, ?_⟩
  intro x hx
  apply hg x
  intro i hi
  simpa only [Equiv.symm_apply_apply] using hx (b ⟨i,hi⟩)

end ClassicalFPP.OrdinaryInduction.Angular
