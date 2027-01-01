import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagTensorRetraction

/-! Equivariance of the rectangular inclusion for every algebraic point. -/

noncomputable section
open Module Matrix Langlands.RealCoveringGroups
  Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 2600
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.RowRotation
open RationalComodule CompactFactor PlaneRotation TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing


open Representation WithConv

variable {A U V W : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (u : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) U) (v : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V) (w : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) W)
  {K : Type} [Group K] (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

theorem tensor_insertion (hs : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hc : ∀ z : (ℂ ⊗[ℝ] A), z*z=z → z=0 ∨ z=1)
    (j : V ⊗[ℂ] W →ₗ[ℂ] U)
    (h : ∀ (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) x y, infinitesimal u D (j (x ⊗ₜ[ℂ] y)) =
      j (infinitesimal v D x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] infinitesimal w D y)) :
    ∀ p x y, pointRepresentation u p (j (x ⊗ₜ[ℂ] y)) =
      j (pointRepresentation v p x ⊗ₜ[ℂ] pointRepresentation w p y) := by
  let := u
  let := v
  let := w
  let := tensor ℂ (ℂ ⊗[ℝ] A) V W
  have hJ : j.rTensor (ℂ ⊗[ℝ] A) ∘ₗ (tensor ℂ (ℂ ⊗[ℝ] A) V W).coact = u.coact ∘ₗ j := by
    apply colinear_of_lieIntertwining_of_connected hs hc j
    intro D z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,map_add]
    | tmul x y =>
      change j (coactComponent (tangentFunctional (ℂ ⊗[ℝ] A) D) (x ⊗ₜ[ℂ] y)) = _
      rw [differential_tensor]
      exact (h D x y).symm
  intro p x y
  exact (atPoint_natural p.ofConv j hJ (x ⊗ₜ[ℂ] y)).trans
    (congrArg j (atPoint_tensor p.ofConv v w x y))

#print axioms tensor_insertion
end ClassicalFPP.OrdinaryGrading.RowRotation
