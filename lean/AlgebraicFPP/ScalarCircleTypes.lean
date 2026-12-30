import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleAction

/-! Restriction and extension of compact multiplicity spaces. -/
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

/-- Under the quotient map the extended action is the tensor product
with the scalar character of degree a. -/
def Extends (q : K × ℂˣ →* J) (a : ℕ) (ρ : Representation ℂ K V)
    (σ : Representation ℂ J W) (e : V ≃ₗ[ℂ] W) : Prop :=
  ∀ k t v, σ (q (k,t)) (e v) = ((t : ℂ) ^ a) • e (ρ k v)

/-- The type on the same vector space with the specified scalar weight. -/
def Above (q : K × ℂˣ →* J) (a : ℕ) (π : Representation ℂ K U)
    (τ : Representation ℂ J U) : Prop :=
  ∀ k t, τ (q (k,t)) = ((t : ℂ) ^ a) • π k

theorem Extends.restrict (h : Extends q a ρ σ e) (k : K) (v : V) :
    σ (q (k,1)) (e v) = e (ρ k v) := by
  rw [h k 1 v,Units.val_one,one_pow,one_smul]

theorem Above.restrict (h : Above q a π τ) (k : K) : τ (q (k,1)) = π k := by
  rw [h k 1,Units.val_one,one_pow,one_smul]

/-- A type occurring on the subgroup has the correct central character
to extend to the same quotient as the ambient module. -/
theorem Extends.exists_type (h : Extends q a ρ σ e)
    (hq : Function.Surjective q) [IsIrreducible π]
    (f : π.IntertwiningMap ρ) (hf : f.toLinearMap ≠ 0) :
    ∃ τ : Representation ℂ J U, Above q a π τ := by
  have hi := (IsIrreducible.injective_or_eq_zero f).resolve_right
    (fun hz ↦ hf (congrArg IntertwiningMap.toLinearMap hz))
  suffices hker : ∀ w, q w = 1 → product π a w = 1 by
    obtain ⟨τ,hτ⟩ := descend q hq (product π a) hker
    exact ⟨τ,fun k t ↦ hτ (k,t)⟩
  rintro ⟨k,t⟩ hkt
  apply LinearMap.ext
  intro u
  apply hi
  apply e.injective
  change e (f ((t : ℂ) ^ a • π k u)) = e (f u)
  have he : f (π k u) = ρ k (f u) := LinearMap.congr_fun (f.isIntertwining' k) u
  rw [map_smul,he,map_smul,← h k t (f u),hkt,map_one,Module.End.one_apply]

/-- The two compact intertwining spaces are canonically isomorphic. -/
def Extends.homEquiv (h : Extends q a ρ σ e) (hq : Function.Surjective q)
    (hτ : Above q a π τ) : π.IntertwiningMap ρ ≃ₗ[ℂ] τ.IntertwiningMap σ where
  toFun f := ⟨e.toLinearMap.comp f.toLinearMap,fun j ↦ by
    obtain ⟨⟨k,t⟩,rfl⟩ := hq j
    apply LinearMap.ext
    intro u
    change e (f (τ (q (k,t)) u)) = σ (q (k,t)) (e (f u))
    have he : f (π k u) = ρ k (f u) := LinearMap.congr_fun (f.isIntertwining' k) u
    rw [hτ k t,LinearMap.smul_apply,map_smul,he,map_smul,h k t]⟩
  invFun f := ⟨e.symm.toLinearMap.comp f.toLinearMap,fun k ↦ by
    apply LinearMap.ext
    intro u
    change e.symm (f (π k u)) = ρ k (e.symm (f u))
    apply e.injective
    rw [e.apply_symm_apply,← h.restrict,e.apply_symm_apply,← hτ.restrict]
    exact LinearMap.congr_fun (f.isIntertwining' _) u⟩
  left_inv f := by ext u; exact e.symm_apply_apply (f u)
  right_inv f := by ext u; exact e.apply_symm_apply (f u)
  map_add' f g := by ext u; exact e.map_add (f u) (g u)
  map_smul' c f := by ext u; exact e.map_smul c (f u)

end ABPTV.ScalarCircle
end ClassicalFPP
