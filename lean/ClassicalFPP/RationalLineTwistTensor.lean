import SharedGK.Modules.Basic
import ClassicalFPP.RationalPointSeparation
import ClassicalFPP.RationalPoints

noncomputable section

open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {B U V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The tensor coaction with both factor coactions specified. -/
abbrev tensorCoactionWith {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (c : TauCeti.Comodule ℂ B E) (d : TauCeti.Comodule ℂ B F) :
    TauCeti.Comodule ℂ B (E ⊗[ℂ] F) :=
  letI := c
  letI := d
  tensor ℂ B E F

local instance lineTwistSourceTensorAddCommGroup : AddCommGroup (U ⊗[ℂ] W) := TensorProduct.addCommGroup
local instance lineTwistTargetTensorAddCommGroup : AddCommGroup (V ⊗[ℂ] W) := TensorProduct.addCommGroup

set_option backward.isDefEq.respectTransparency false in
/-- An equality of scalar characters cancels a twist on an arbitrary coefficient
when tensored with the corresponding scalar representations. -/
theorem lineTwistTensorEquiv_colinear (hB : AlgebraicPointsSeparate B)
    (cU : TauCeti.Comodule ℂ B U) (cV : TauCeti.Comodule ℂ B V)
    (cW dW : TauCeti.Comodule ℂ B W) (e : U ≃ₗ[ℂ] V)
    (a b d : (B →ₐ[ℂ] ℂ) → ℂ)
    (hU : ∀ p u, atPoint p cU u = a p • u)
    (hV : ∀ p v, atPoint p cV v = d p • v)
    (hW : ∀ p w, atPoint p cW w = b p • atPoint p dW w)
    (hab : ∀ p, a p * b p = d p) :
    (e.rTensor W).toLinearMap.rTensor B ∘ₗ (tensorCoactionWith cU cW).coact =
      (tensorCoactionWith cV dW).coact ∘ₗ (e.rTensor W).toLinearMap := by
  apply colinear_of_algebraicPoints hB
  intro p z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z t hz ht => simp only [map_add, hz, ht]
  | tmul u w =>
    change (e.rTensor W) (atPoint p (tensorCoactionWith cU cW) (u ⊗ₜ[ℂ] w)) =
      atPoint p (tensorCoactionWith cV dW) (e u ⊗ₜ[ℂ] w)
    rw [show atPoint p (tensorCoactionWith cU cW) (u ⊗ₜ[ℂ] w) =
        atPoint p cU u ⊗ₜ[ℂ] atPoint p cW w from atPoint_tensor p cU cW u w,
      show atPoint p (tensorCoactionWith cV dW) (e u ⊗ₜ[ℂ] w) =
        atPoint p cV (e u) ⊗ₜ[ℂ] atPoint p dW w from atPoint_tensor p cV dW (e u) w,
      hU, hW, hV, TensorProduct.smul_tmul_smul, map_smul, hab,
      LinearEquiv.rTensor_tmul, ← TensorProduct.smul_tmul']

end ClassicalFPP.RationalComodule
