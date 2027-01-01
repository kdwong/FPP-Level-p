import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagPlaneLifts
import AlgebraicFPP.CompactRestrictionQuotient
import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.SectionSixDefiningActions

/-! The equivariant projection onto a tensor product of compact modules. -/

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


open private exists_rational_retraction from AlgebraicFPP.CompactRestrictionQuotient
open Representation WithConv

variable {A U V W : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (u : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) U) (v : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V) (w : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) W)
  {K : Type} [Group K] (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

theorem tensor_retraction (hs : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hc : ∀ z : (ℂ ⊗[ℝ] A), z*z=z → z=0 ∨ z=1) (hr : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (j : V ⊗[ℂ] W →ₗ[ℂ] U) (hj : Function.Injective j)
    (h : ∀ (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) x y, infinitesimal u D (j (x ⊗ₜ[ℂ] y)) =
      j (infinitesimal v D x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] infinitesimal w D y)) :
    ∃ r : IntertwiningMap ((pointRepresentation u).comp κ)
        (Representation.tprod ((pointRepresentation v).comp κ) ((pointRepresentation w).comp κ)),
        ∀ z, r (j z) = z := by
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
  obtain ⟨r,hR⟩ := exists_rational_retraction hs hr (tensor ℂ (ℂ ⊗[ℝ] A) V W) u ⟨j,hJ⟩ hj
  refine ⟨⟨r.toLinearMap,?_⟩,hR⟩
  intro k
  apply LinearMap.ext
  intro z
  have ht : atPoint (κ k).ofConv (tensor ℂ (ℂ ⊗[ℝ] A) V W) =
      (Representation.tprod ((pointRepresentation v).comp κ) ((pointRepresentation w).comp κ)) k := by
    apply TensorProduct.ext'
    intro x y
    exact atPoint_tensor (κ k).ofConv v w x y
  exact (atPoint_natural (κ k).ofConv r.toLinearMap r.map_coact z).symm.trans
    (LinearMap.congr_fun ht _)

#print axioms tensor_retraction
end ClassicalFPP.OrdinaryGrading.RowRotation
