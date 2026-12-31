import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTwoRows

/-! Simultaneous generation and separation by operators in one row. -/

noncomputable section
open Module
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {M : Type} [AddCommGroup M] [Module ℂ M]


namespace TwoRows
variable {A B : Subalgebra ℂ (End ℂ M)} {u : M}
  (h : TwoRows A B)
include h

theorem onto (hu : u ≠ 0) : Function.Surjective (TensorProduct.lift (multiply A B u)) := by
  let f := TensorProduct.lift (multiply A B u)
  apply LinearMap.range_eq_top.mp
  apply h.simple
  · rintro a ha _ ⟨t,rfl⟩
    refine ⟨TensorProduct.map (act u ⟨a,ha⟩) LinearMap.id t,?_⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul v x => rw [TensorProduct.map_tmul,LinearMap.id_apply,TensorProduct.lift.tmul,
          TensorProduct.lift.tmul,h.left]
  · rintro b hb _ ⟨t,rfl⟩
    refine ⟨TensorProduct.map LinearMap.id (act u ⟨b,hb⟩) t,?_⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul v x => rw [TensorProduct.map_tmul,LinearMap.id_apply,TensorProduct.lift.tmul,
          TensorProduct.lift.tmul,h.right]
  · intro he
    have hmem : u ∈ LinearMap.range f := ⟨(⟨u,self_mem A u⟩ : cyclic A u) ⊗ₜ[ℂ]
        (⟨u,self_mem B u⟩ : cyclic B u),mul_point u _⟩
    rw [show LinearMap.range f = ⊥ from he] at hmem
    exact hu hmem

/-- No nonzero element of one algebra can kill a nonzero cyclic
subspace for that same algebra. -/
theorem separates {p : End ℂ M} (hp : p ∈ A) (hne : p ≠ 0)
    {v : M} (hv : v ≠ 0) : ∃ a ∈ A, p (a v) ≠ 0 := by
  by_contra! hn
  apply hne
  apply LinearMap.ext
  intro z
  obtain ⟨t,rfl⟩ := h.onto hv z
  change p _ = 0
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  | tmul y x =>
    obtain ⟨a,ha,ea⟩ := express y
    obtain ⟨b,hb,eb⟩ := express x
    rw [TensorProduct.lift.tmul,h.mul_right y x hb eb,h.commute _ hp _ hb,← ea,hn a ha,map_zero]

theorem fixed_by_other {a : End ℂ M} {c : ℂ} (ha : a ∈ A) (he : a u = c • u)
    {v : M} (hv : v ∈ cyclic B u) : a v = c • v := by
  obtain ⟨b,hb,eb⟩ := express (⟨v,hv⟩ : cyclic B u)
  change b u = v at eb
  rw [←eb,h.commute _ ha _ hb,he,map_smul]

/-- A projection in the first algebra whose image on the first
cyclic subspace is the highest line. -/
structure TopProjection (A : Subalgebra ℂ (End ℂ M)) (u : M) where
  p : A
  fixes : p.val u = u
  line : ∀ w ∈ cyclic A u, p.val w ∈ ℂ ∙ u

theorem project (P : TopProjection A u) (hu : u ≠ 0) (z : M) :
    P.p.val z ∈ cyclic B u := by
  obtain ⟨t,rfl⟩ := h.onto hu z
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
  | tmul v x =>
    obtain ⟨b,hb,eb⟩ := express x
    rw [TensorProduct.lift.tmul,h.mul_right v x hb eb,h.commute _ P.p.property _ hb]
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (P.line _ v.property)
    rw [←hc,map_smul,eb]
    exact Submodule.smul_mem _ _ x.property

theorem moves (P : TopProjection A u) (hu : u ≠ 0)
    {z : M} (hz : z ≠ 0) : ∃ a ∈ A, a z ∈ cyclic B u ∧ a z ≠ 0 := by
  have np : P.p.val ≠ 0 := fun he ↦ hu (P.fixes.symm.trans (by rw [he];rfl))
  obtain ⟨a,ha,ea⟩ := h.separates P.p.property np hz
  exact ⟨P.p.val * a,A.mul_mem P.p.property ha,h.project P hu _,ea⟩

end TwoRows
end ClassicalFPP.SectionSeven
