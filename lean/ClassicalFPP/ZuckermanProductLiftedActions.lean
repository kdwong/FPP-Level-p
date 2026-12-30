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


/-- A lift intertwining the central factor and commuting with the
exterior operators on the original morphism intertwines both factors. -/
theorem lifted_product_intertwines
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (hBc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] C)))
    (X : Representations.{u} (PP)) (Y : Representations.{u} Q)
    (G : Representations.{u} P) (N : Representations.{u} T)
    (f : X.V →ₗ[ℂ] Y.V ⊗[ℂ] N.V)
    (hf : IntertwinesRestriction LieHom.id (rr).coordinate.toCoalgHom.toLinearMap
      X (productPairTensor Q T hBc Y N) f)
    (F : X.V →ₗ[ℂ] G.V ⊗[ℂ] N.V)
    (hF : ∀ l : Module.Dual ℂ N.V, (leftPart T X).Intertwines G ((LinearMap.tensorComponent l).comp F))
    (hcomm : ∀ (a : X.V →ₗ[ℂ] X.V) (b : N.V →ₗ[ℂ] N.V),
      (leftPart T X).Intertwines (leftPart T X) a →
      f.comp a = (b.lTensor Y.V).comp f → F.comp a = (b.lTensor G.V).comp F) :
    X.Intertwines (productPairTensor P T hAc G N) F := by
  let W := productPairTensor P T hAc G N
  have hcentral := central_intertwines_of_contractions T X G N F hF
  have hright (x : h) (v : X.V) : F (X.action (0, x) v) = (N.action x).lTensor G.V (F v) := by
    have hh : f.comp (X.action (0, x)) = ((N.action x).lTensor Y.V).comp f := by
      apply LinearMap.ext
      intro v
      exact (hf.1 (0, x) v).trans (tensor_action_right T hBc Y N x (f v))
    exact LinearMap.congr_fun (hcomm _ _ (rightLie_intertwines_left T hA X x) hh) v
  have hcompact (b : productCoordinatePoints C) (v : X.V) :
      F (secondAction T X b v) = (atPoint b.ofConv N.coaction).lTensor G.V (F v) := by
    have h₁ : toConv ((1 : productCoordinatePoints B).ofConv.comp r.coordinate.toAlgHom) = (1 : productCoordinatePoints A) := by
      apply WithConv.ext
      apply AlgHom.ext
      intro z
      simp only [ofConv_toConv, AlgHom.comp_apply, AlgHom.convOne_apply,
        CoalgHomClass.counit_comp_apply]
      exact congrArg (algebraMap ℂ ℂ) (CoalgHomClass.counit_comp_apply r.coordinate z)
    have hh : f.comp (secondAction T X b) = ((atPoint b.ofConv N.coaction).lTensor Y.V).comp f := by
      apply LinearMap.ext
      intro v
      have hp := atPoint_intertwinesRestriction (rr).coordinate.toAlgHom hf
        ((productPoint B C) (1, b)).ofConv v
      rw [restriction_point T r, h₁] at hp
      exact hp.symm.trans (tensor_atPoint_second T hBc Y N b (f v))
    exact LinearMap.congr_fun (hcomm _ _ (rightCompact_intertwines_left T hA X b) hh) v
  have hh := productIntertwinesRestriction_of_factors T (GKCoordinates.CompactRestriction.identity P)
    (X := X) (Y := W) F hAc
    (fun x v ↦ (hcentral.1 x v).trans (tensor_action_left T hAc G N x (F v)).symm)
    (fun x v ↦ (hright x v).trans (tensor_action_right T hAc G N x (F v)).symm)
    (fun a v ↦ (hcentral.2 a v).trans (tensor_atPoint_first T hAc G N a (F v)).symm)
    (fun a v ↦ (hcompact a v).trans (tensor_atPoint_second T hAc G N a (F v)).symm)
  rwa [productPairCoordinates_restrictFirst_identity_coordinate] at hh

end ClassicalFPP.Representations
