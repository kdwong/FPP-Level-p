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


theorem contractions_of_product_restriction
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (hBc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] C)))
    (X : Representations.{u} (PP)) (Y : Representations.{u} Q) (N : Representations.{u} T)
    (f : X.V →ₗ[ℂ] Y.V ⊗[ℂ] N.V)
    (hf : IntertwinesRestriction LieHom.id (rr).coordinate.toCoalgHom.toLinearMap
      X (productPairTensor Q T hBc Y N) f) :
    ∀ l : Module.Dual ℂ N.V, IntertwinesRestriction LieHom.id r.coordinate.toCoalgHom.toLinearMap
      (leftPart T X) Y ((LinearMap.tensorComponent l).comp f) := by
  have hL (x : g) (v : X.V) : f (X.action (x, 0) v) = (Y.action x).rTensor N.V (f v) := by
    exact (hf.1 (x, 0) v).trans (tensor_action_left T hBc Y N x (f v))
  have hK (a : productCoordinatePoints B) (v : X.V) :
      f (firstAction T X (toConv (a.ofConv.comp r.coordinate.toAlgHom)) v) =
        (atPoint a.ofConv Y.coaction).rTensor N.V (f v) := by
    have hp := atPoint_intertwinesRestriction (rr).coordinate.toAlgHom hf
      ((productPoint B C) (a, 1)).ofConv v
    rw [restriction_point T r] at hp
    exact hp.symm.trans (tensor_atPoint_first T hBc Y N a (f v))
  exact contractions_of_central_intertwines T hB X Y N f r.coordinate.toAlgHom hL hK r rfl

theorem contractions_of_product_intertwiner
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (X : Representations.{u} (PP)) (G : Representations.{u} P) (N : Representations.{u} T)
    (f : X.V →ₗ[ℂ] G.V ⊗[ℂ] N.V)
    (hf : X.Intertwines (productPairTensor P T hAc G N) f) :
    ∀ l : Module.Dual ℂ N.V, (leftPart T X).Intertwines G ((LinearMap.tensorComponent l).comp f) := by
  apply contractions_of_product_restriction T (GKCoordinates.CompactRestriction.identity P)
    hA hAc X G N f
  rwa [productPairCoordinates_restrictFirst_identity_coordinate]

end ClassicalFPP.Representations
