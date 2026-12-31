import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTensorFrame
import ClassicalFPP.PairTensorFactorAction
import ClassicalFPP.PairCoordinateTransport

/-! The external tensor representation on the pullbacks to a common pair. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 975000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]

namespace ParityTensor
variable {C n J H I : Type} [CommRing C] [HopfAlgebra ℂ C]
  [LieRing n] [LieAlgebra ℂ n] {L : GKCoordinates C n} [L.Presentation]
  [Group J] [Group H] [Group I]

structure Projection (P : GKCoordinates A g) (M : GKCoordinates B m) where
  alg : B →ₐc[ℂ] A
  lie : g →ₗ⁅ℂ⁆ m
  tangent : ∀ D : AlgebraicGroupLieAlgebra ℂ A,
    lie (P.inclusion D) = M.inclusion (coordinateTangentMap alg D)
  adjoint : ∀ (k : A →ₐ[ℂ] ℂ) z, lie (atPoint k P.adjoint z) =
    atPoint (k.comp alg.toAlgHom) M.adjoint (lie z)

namespace Projection
variable (p : Projection P M) (q : Projection P L)
    (a : J →* WithConv (A →ₐ[ℂ] ℂ))
    (b : H →* WithConv (B →ₐ[ℂ] ℂ))
    (c : I →* WithConv (C →ₐ[ℂ] ℂ))
    (u : J →* H) (v : J →* I)
    (hu : ∀ t, (b (u t)).ofConv = (a t).ofConv.comp p.alg.toAlgHom)
    (hv : ∀ t, (c (v t)).ofConv = (a t).ofConv.comp q.alg.toAlgHom)
    (Y : Representations.{0} M) (W : Representations.{0} L)

abbrev pull := pairCoordinateTransport M P p.alg p.lie p.tangent p.adjoint hP.separates Y

include hu in
theorem pull_point (t : J) :
    atPoint (a t).ofConv (p.pull Y).coaction =
      ((pointRepresentation Y.coaction).comp b) (u t) := by
  apply LinearMap.ext
  intro x
  unfold pull
  rw [pairCoordinateTransport_coaction,pairCoordinate_corestrict_atPoint,← hu]
  rfl

def frame (hu : ∀ t, (b (u t)).ofConv = (a t).ofConv.comp p.alg.toAlgHom)
    (hv : ∀ t, (c (v t)).ofConv = (a t).ofConv.comp q.alg.toAlgHom)
    (hs : Function.Surjective (p.lie.prod q.lie)) :
    TensorFrame P a u v ((pointRepresentation Y.coaction).comp b) Y.action
      ((pointRepresentation W.coaction).comp c) W.action where
  pair := (p.pull Y).rationalTensorProduct (q.pull W)
  equiv := LinearEquiv.refl ℂ _
  lie := p.lie.prod q.lie
  onto := hs
  compact t x := by
    change atPoint (a t).ofConv ((p.pull Y).rationalTensorProduct (q.pull W)).coaction x = _
    rw [pairTensor_atPoint,p.pull_point a b u hu Y t,q.pull_point a c v hv W t]
    rfl
  action z x := by
    change ((p.pull Y).rationalTensorProduct (q.pull W)).action z x = _
    let A : End ℂ (Y.V ⊗[ℂ] W.V) := ((p.pull Y).rationalTensorProduct (q.pull W)).action z
    have h : A = (Y.action (p.lie z)).rTensor W.V + (W.action (q.lie z)).lTensor Y.V := by
      apply TensorProduct.ext'
      intro y w
      rw [LinearMap.add_apply,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul]
      rfl
    exact LinearMap.congr_fun h x

#print axioms frame
end Projection
end ParityTensor
end ClassicalFPP.SectionSeven
