import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneNormalizesSlice

/-! The normalizer of the even row algebra preserves the two tensor factors. -/
noncomputable section
open Module
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.TwoRows
variable {M : Type} [AddCommGroup M] [Module ℂ M]
  {A B : Subalgebra ℂ (End ℂ M)} {u : M}
  (h : TwoRows A B) (P : TopProjection A u) (hu : u ≠ 0)
local notation "V" => cyclic A u
local notation "X" => cyclic B u
local notation "f" => multiply A B u


include h in
theorem mul_flip (v : V) (x : X) :
    multiply B A u x v = (f) v x := by
  obtain ⟨a,ha,ea⟩ := express v
  rw [h.flip.mul_right x v ha ea,h.mul_left v x ha ea]

variable [FiniteDimensional ℂ M] (Q : TopProjection B u)
include h P Q hu in
theorem normalize_product (S : M ≃ₗ[ℂ] M) (hS : Normalizes A S) :
    ∃ (p : (V) ≃ₗ[ℂ] (V)) (q : (X) ≃ₗ[ℂ] (X)),
      ∀ v x, S ((f) v x) = (f) (p v) (q x) := by
  obtain ⟨w,q,eq⟩ := h.normalize_slice P hu S hS
  have hm (v : V) : ∃ y : V, ∀ x : X, S ((f) v x) = (f) y (q x) := by
    obtain ⟨a,ha,ea⟩ := express v
    obtain ⟨b,hb,eb⟩ := hS a ha
    exact ⟨act u ⟨b,hb⟩ w,fun x ↦ by rw [h.mul_left _ _ ha ea,eb,eq,h.left]⟩
  choose y hy using hm
  let x₀ : X := ⟨u,self_mem B u⟩
  have hx : q x₀ ≠ 0 := fun e ↦ hu (congrArg Subtype.val (q.injective (e.trans q.map_zero.symm)))
  have hi : Function.Injective ((f).flip (q x₀)) := by
    intro v v' he
    apply h.flip.mul_injective Q hu _ hx
    rw [h.mul_flip,h.mul_flip]
    exact he
  let p : End ℂ (V) :=
    { toFun := y
      map_add' := fun v v' ↦ hi (by
        rw [map_add]
        change (f) (y (v + v')) _ = (f) (y v) _ + (f) (y v') _
        rw [← hy,← hy,← hy,map_add,LinearMap.add_apply,map_add])
      map_smul' := fun c v ↦ hi (by
        rw [map_smul]
        change (f) (y (c • v)) _ = c • (f) (y v) _
        rw [← hy,← hy,map_smul,LinearMap.smul_apply,map_smul]) }
  have hp : Function.Injective p := by
    intro v v' hv
    apply Subtype.ext
    apply S.injective
    rw [← mul_point u v,← mul_point u v',hy,hy]
    rw [show y v = y v' from hv]
  exact ⟨LinearEquiv.ofBijective p ⟨hp,LinearMap.injective_iff_surjective.mp hp⟩,q,hy⟩

#print axioms normalize_product
end ClassicalFPP.SectionSeven.TwoRows
