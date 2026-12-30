import AlgebraicFPP.InvariantExtension
import Mathlib.LinearAlgebra.Multilinear.TensorProduct

/-! The product of two infinitesimally invariant multilinear forms on disjoint sets of arguments. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct
namespace InvariantAt
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {m n : ℕ}
  (f : Module.Dual ℂ (Sym[ℂ]^m g)) (h : Module.Dual ℂ (Sym[ℂ]^n g))
local notation "I" => Fin m ⊕ Fin n
local notation "J" => Fin (m+n)
local notation "τ" => SymmetricPower.tprod ℂ

def outer : MultilinearMap ℂ (fun _ : I ↦ g) ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.compMultilinearMap
    ((f.compMultilinearMap τ).domCoprod (h.compMultilinearMap τ))

theorem outer_apply (x : I → g) :
    outer f h x = f (τ (x ∘ Sum.inl)) * h (τ (x ∘ Sum.inr)) := rfl

theorem outer_invariant (X : g) (hf : InvariantAt f X) (hh : InvariantAt h X)
    (x : I → g) :
    ∑ i, outer f h (Function.update x i ⁅X,x i⁆) = 0 := by
  have hl (i : Fin m) (y : g) : outer f h (Function.update x (.inl i) y) =
      f (τ (Function.update (x ∘ Sum.inl) i y)) * h (τ (x ∘ Sum.inr)) := by
    rw [outer_apply,Function.update_comp_eq_of_injective x Sum.inl_injective,
      Function.update_comp_eq_of_forall_ne x y (fun _ ↦ Sum.inr_ne_inl)]
  have hr (i : Fin n) (y : g) : outer f h (Function.update x (.inr i) y) =
      f (τ (x ∘ Sum.inl)) * h (τ (Function.update (x ∘ Sum.inr) i y)) := by
    rw [outer_apply,Function.update_comp_eq_of_injective x Sum.inr_injective,
      Function.update_comp_eq_of_forall_ne x y (fun _ ↦ Sum.inl_ne_inr)]
  rw [Fintype.sum_sum_type]
  simp_rw [hl,hr]
  rw [← Finset.sum_mul,← Finset.mul_sum]
  have h₁ := hf (x ∘ Sum.inl)
  have h₂ := hh (x ∘ Sum.inr)
  simp only [Function.comp_apply] at h₁ h₂
  rw [h₁,h₂,zero_mul,mul_zero,add_zero]

end InvariantAt

end ClassicalFPP.ABPTV
