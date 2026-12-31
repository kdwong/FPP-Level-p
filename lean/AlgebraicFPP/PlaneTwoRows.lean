import SharedGK.Modules.Basic
import ClassicalFPP.SimpleTensorEvaluation

/-! Cyclic subspaces for commuting actions on a finite-dimensional module. -/
noncomputable section
open Module
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {M : Type} [AddCommGroup M] [Module ℂ M]

/-- Two commuting associative actions having no proper common invariant subspace. -/
structure TwoRows (A B : Subalgebra ℂ (End ℂ M)) : Prop where
  commute : ∀ a ∈ A, ∀ b ∈ B, ∀ w, a (b w) = b (a w)
  simple : ∀ W : Submodule ℂ M, (∀ a ∈ A, ∀ w ∈ W, a w ∈ W) →
    (∀ b ∈ B, ∀ w ∈ W, b w ∈ W) → W ≠ ⊥ → W = ⊤

namespace TwoRows
def cyclic (A : Subalgebra ℂ (End ℂ M)) (u : M) : Submodule ℂ M :=
  LinearMap.range ((LinearMap.applyₗ (R := ℂ) u).comp A.val.toLinearMap)

variable {A B : Subalgebra ℂ (End ℂ M)} {u : M}

theorem self_mem (A : Subalgebra ℂ (End ℂ M)) (u : M) : u ∈ cyclic A u := ⟨1,rfl⟩

theorem express (v : cyclic A u) : ∃ a ∈ A, a u = v.val := by
  obtain ⟨a,h⟩ := v.property
  exact ⟨a.val,a.property,h⟩

theorem closed {a : End ℂ M} (ha : a ∈ A) {v : M} (hv : v ∈ cyclic A u) : a v ∈ cyclic A u := by
  obtain ⟨b,hb,e⟩ := express (⟨v,hv⟩ : cyclic A u)
  exact ⟨⟨a*b,A.mul_mem ha hb⟩,congrArg a e⟩

def act (u : M) (a : A) : End ℂ (cyclic A u) := a.val.restrict fun _ hv ↦ closed a.property hv

variable (h : TwoRows A B)

include h in
theorem flip : TwoRows B A :=
  ⟨fun b hb a ha v ↦ (h.commute a ha b hb v).symm,fun W hb ha ↦ h.simple W ha hb⟩

private def point (A : Subalgebra ℂ (End ℂ M)) (u : M) : A →ₗ[ℂ] cyclic A u :=
  ((LinearMap.applyₗ (R := ℂ) u).comp A.val.toLinearMap).rangeRestrict

private theorem section_exists (A : Subalgebra ℂ (End ℂ M)) (u : M) :
    ∃ f : cyclic A u →ₗ[ℂ] A, ∀ v, (f v).val u = v.val := by
  obtain ⟨f,hf⟩ := (point A u).exists_rightInverse_of_surjective (by
    apply LinearMap.range_eq_top.mpr
    intro v
    obtain ⟨a,ha⟩ := v.property
    exact ⟨a,Subtype.ext ha⟩)
  exact ⟨f,fun v ↦ congrArg Subtype.val (DFunLike.congr_fun hf v)⟩

def multiply (A B : Subalgebra ℂ (End ℂ M)) (u : M) :
    cyclic A u →ₗ[ℂ] cyclic B u →ₗ[ℂ] M :=
  (LinearMap.lcomp ℂ M (cyclic B u).subtype).comp
    (A.val.toLinearMap.comp (section_exists A u).choose)

variable (u) in
theorem mul_point (v : cyclic A u) : multiply A B u v ⟨u,self_mem B u⟩ = v.val :=
  (section_exists A u).choose_spec v

include h
theorem mul_right (v : cyclic A u) (x : cyclic B u) {b : End ℂ M} (hb : b ∈ B)
    (hx : b u = x.val) : multiply A B u v x = b v.val := by
  let a := (section_exists A u).choose v
  change a.val x.val = _
  rw [← hx,h.commute _ a.property _ hb,(show a.val u = v.val from (section_exists A u).choose_spec v)]

theorem mul_left (v : cyclic A u) (x : cyclic B u) {a : End ℂ M} (ha : a ∈ A)
    (hv : a u = v.val) : multiply A B u v x = a x.val := by
  obtain ⟨b,hb,hx⟩ := express x
  rw [h.mul_right v x hb hx,←hv,←h.commute _ ha _ hb,hx]

theorem left (a : A) (v : cyclic A u) (x : cyclic B u) :
    multiply A B u (act u a v) x = a.val (multiply A B u v x) := by
  obtain ⟨b,hb,hx⟩ := express x
  rw [h.mul_right _ x hb hx,h.mul_right _ x hb hx,h.commute _ a.property _ hb]
  rfl

theorem right (b : B) (v : cyclic A u) (x : cyclic B u) :
    multiply A B u v (act u b x) = b.val (multiply A B u v x) := by
  obtain ⟨a,ha,hv⟩ := express v
  rw [h.mul_left v _ ha hv,h.mul_left v _ ha hv,←h.commute _ ha _ b.property]
  rfl

end TwoRows
end ClassicalFPP.SectionSeven
