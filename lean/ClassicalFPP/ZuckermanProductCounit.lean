import ClassicalFPP.ZuckermanProductIntertwining

noncomputable section

open CategoryTheory LieAlgebra WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct RingTheory.LinearMap

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 265000

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local implicit_reducible] inflate restrictCompact restrictLieFunctor
attribute [local implicit_reducible] zuckermanFunctor productPairTensorRight

universe u

variable {A B C g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing C] [HopfAlgebra ℝ C] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {Q : GKCoordinates (ℂ ⊗[ℝ] B) g} [Q.Presentation]
  (T : GKCoordinates (ℂ ⊗[ℝ] C) h) [T.Presentation] (r : GKCoordinates.CompactRestriction P Q)

local notation "PP" => productPairCoordinates P T
local notation "QQ" => productPairCoordinates Q T
local notation "rr" => productPairCoordinates_restrictFirst P T r

open ProductZuckerman
attribute [local instance] ProductZuckerman.productCoordinatePointGroup


private theorem linear_composite_zero
    {D E : Type u} [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
    (e : D →ₗ[ℂ] E) (a : D →ₗ[ℂ] D) (b : E →ₗ[ℂ] E)
    : e (a 0) = b (e 0) := by
  rw [a.map_zero,e.map_zero,b.map_zero]

/-- Tensoring an intertwining operator with the identity of an
independent factor preserves equivariance for the product restriction. -/
theorem rTensor_intertwines_restriction
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (hBc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] C)))
    (G : Representations.{u} P) (Y : Representations.{u} Q) (N : Representations.{u} T)
    (e : G.V →ₗ[ℂ] Y.V)
    (he : IntertwinesRestriction LieHom.id r.coordinate.toCoalgHom.toLinearMap G Y e) :
    IntertwinesRestriction (P := productPairCoordinates P T) (Q := productPairCoordinates Q T)
      LieHom.id (rr).coordinate.toCoalgHom.toLinearMap
      (productPairTensor P T hAc G N) (productPairTensor Q T hBc Y N)
      (e.rTensor N.V) := by
  let Z := productPairTensor Q T hBc Y N
  let W := productPairTensor P T hAc G N
  let er := e.rTensor N.V
  apply productIntertwinesRestriction_of_factors T r (X := W) (Y := Z) er hBc
  · intro x v
    rw [tensor_action_left T hAc, tensor_action_left T hBc]
    induction v using TensorProduct.induction_on with
    | zero => exact linear_composite_zero er _ _
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul v w =>
        change G.V at v
        change N.V at w
        change e (G.action x v) ⊗ₜ[ℂ] w = Y.action x (e v) ⊗ₜ[ℂ] w
        exact congrArg (fun u : Y.V ↦ u ⊗ₜ[ℂ] w) (he.1 x v)
  · intro x v
    rw [tensor_action_right T hAc, tensor_action_right T hBc]
    induction v using TensorProduct.induction_on with
    | zero => exact linear_composite_zero er _ _
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul v w =>
        change G.V at v
        change N.V at w
        rfl
  · intro a v
    rw [tensor_atPoint_first T hAc, tensor_atPoint_first T hBc]
    induction v using TensorProduct.induction_on with
    | zero => exact linear_composite_zero er _ _
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul v w =>
        change G.V at v
        change N.V at w
        change e (atPoint (a.ofConv.comp r.coordinate.toAlgHom) G.coaction v) ⊗ₜ[ℂ] w =
          atPoint a.ofConv Y.coaction (e v) ⊗ₜ[ℂ] w
        exact congrArg (fun u : Y.V ↦ u ⊗ₜ[ℂ] w)
          (atPoint_intertwinesRestriction r.coordinate.toAlgHom he a.ofConv v).symm
  · intro a v
    rw [tensor_atPoint_second T hAc, tensor_atPoint_second T hBc]
    induction v using TensorProduct.induction_on with
    | zero => exact linear_composite_zero er _ _
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul v w =>
        change G.V at v
        change N.V at w
        rfl

end ClassicalFPP.Representations
