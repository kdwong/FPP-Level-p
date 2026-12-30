import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleTypes
import ClassicalFPP.SectionNineBranching

/-! Full isotypic spaces and tensor neighbors on the scalar extension. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle

variable {K J V : Type} [Group K] [Group J] [AddCommGroup V] [Module ℂ V]

open Representation
variable {W U : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {q : K × ℂˣ →* J} {a : ℕ} {ρ : Representation ℂ K V}
  {σ : Representation ℂ J W} {e : V ≃ₗ[ℂ] W}
  {π : Representation ℂ K U} {τ : Representation ℂ J U}


theorem Extends.occurs (h : Extends q a ρ σ e) (hq : Function.Surjective q)
    (hτ : Above q a π τ) :
    (∃ f : τ.IntertwiningMap σ, f.toLinearMap ≠ 0) ↔
      ∃ f : π.IntertwiningMap ρ, f.toLinearMap ≠ 0 := by
  let E := h.homEquiv hq hτ
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨E.symm f,fun hz ↦ hf ?_⟩
    have hx : E.symm f = 0 := IntertwiningMap.toLinearMap_injective _ _ hz
    exact congrArg IntertwiningMap.toLinearMap (E.symm.injective (hx.trans E.symm.map_zero.symm))
  · rintro ⟨f,hf⟩
    refine ⟨E f,fun hz ↦ hf ?_⟩
    have hx : E f = 0 := IntertwiningMap.toLinearMap_injective _ _ hz
    exact congrArg IntertwiningMap.toLinearMap (E.injective (hx.trans E.map_zero.symm))

/-- The full isotypic spaces, with all multiplicities, correspond. -/
theorem Extends.isotypic_iff (h : Extends q a ρ σ e) (hq : Function.Surjective q)
    (hτ : Above q a π τ) (v : V) :
    e v ∈ isotypic τ σ ↔ v ∈ isotypic π ρ := by
  let E := h.homEquiv hq hτ
  constructor
  · intro hv
    have hh : ∀ w ∈ isotypic τ σ, e.symm w ∈ isotypic π ρ :=
      SectionNine.map_isotypic (f := e.symm.toLinearMap)
        (fun f u ↦ ⟨E.symm f ⊗ₜ[ℂ] u,rfl⟩)
    exact (e.symm_apply_apply v) ▸ hh _ hv
  · have hh : ∀ w ∈ isotypic π ρ, e w ∈ isotypic τ σ :=
      SectionNine.map_isotypic (f := e.toLinearMap)
        (fun f u ↦ ⟨E f ⊗ₜ[ℂ] u,rfl⟩)
    exact hh v

theorem Above.extends_refl (h : Above q a π τ) :
    Extends q a π τ (LinearEquiv.refl ℂ U) := by
  intro k t u
  rw [h k t]
  rfl

/-- The scalar circle acts trivially on the isotropy representation.
Hence tensoring by the latter preserves the scalar degree. -/
theorem Above.tensor (h : Above q a π τ)
    (δ : Representation ℂ K V) (γ : Representation ℂ J V)
    (hγ : ∀ k t, γ (q (k,t)) = δ k) :
    Above q a (π.tprod δ) (τ.tprod γ) := by
  intro k t
  apply TensorProduct.ext'
  intro u v
  change τ (q (k,t)) u ⊗ₜ[ℂ] γ (q (k,t)) v =
    ((t : ℂ) ^ a) • (π k u ⊗ₜ[ℂ] δ k v)
  rw [h k t,hγ,LinearMap.smul_apply,TensorProduct.smul_tmul']


end ABPTV.ScalarCircle
end ClassicalFPP
