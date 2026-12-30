import SharedGK.HeckeAlgebras.PairRestrictionData
import ClassicalFPP.InjectiveCorestriction
import ClassicalFPP.RationalLieAction

/-! Differentiation of a restricted compact representation. -/
noncomputable section
open Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} {Q : GKCoordinates B g}
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The differential of a restricted compact representation is
the pullback of the differential along the tangent homomorphism. -/
theorem GKCoordinates.CompactRestriction.restricted_action
    (r : GKCoordinates.CompactRestriction P Q) (c : TauCeti.Comodule ℂ A V)
    (T : AlgebraicGroupLieAlgebra ℂ B) :
    letI := c
    letI := corestrictRationalComodule r.coordinate.toCoalgHom c
    lieAction (B := B) V T = lieAction (B := A) V (r.tangent T) := by
  apply LinearMap.ext
  intro v
  change LinearMap.tensorComponent (tangentFunctional B T)
    (TensorProduct.map LinearMap.id r.coordinate.toCoalgHom.toLinearMap (c.coact v)) =
    LinearMap.tensorComponent (tangentFunctional A (r.tangent T)) (c.coact v)
  rw [LinearMap.tensorComponent_map,LinearMap.id_apply,r.tangent_eq]

end ClassicalFPP
