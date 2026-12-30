import AlgebraicFPP.ReflectionTangent
import SharedGK.Modules.Basic
import AlgebraicFPP.ReflectionCoordinates
import AlgebraicFPP.TangentRestrictionFormula
import AlgebraicFPP.TangentCover
import ClassicalFPP.PairCoordinateTransport

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
namespace ClassicalFPP.ABPTV.ReflectionPair
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} {Q : GKCoordinates B l}
    (S : P.Presentation) (R : Q.Presentation) (C : ReflectionPair S.pair R.pair)

/-- Passing from the full orthogonal group to its identity
component leaves the Lie algebra unchanged. -/
theorem coordinate_tangent_onto :
    Function.Surjective (coordinateTangentMap (coordinateMap S R C)) := by
  intro X
  obtain ⟨Y,hY⟩ := C.cosets.tangent_surj C.coord C.onto C.point C.regular
    (coordinateTangentMap R.coord.symm.toBialgHom X)
  refine ⟨coordinateTangentMap S.coord.toBialgHom Y,?_⟩
  have hS : coordinateTangentMap S.coord.symm.toBialgHom
      (coordinateTangentMap S.coord.toBialgHom Y) = Y := coordinateTangentMap_inverse S.coord.symm Y
  rw [coordinateMap, coordinateTangentMap_comp, coordinateTangentMap_comp,
    LieHom.comp_apply, LieHom.comp_apply, hS, hY,
    coordinateTangentMap_inverse]

/-- The compact representation obtained by restricting a rational
orthogonal representation to the connected component. -/
theorem restricted_action {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ B V) :
    S.action (corestrictRationalComodule (coordinateMap S R C).toCoalgHom c) =
      (R.action c).comp C.i := by
  ext k v
  rw [S.action_apply, MonoidHom.comp_apply, R.action_apply, coordinate_point S R C k]
  exact SectionFour.pairCoordinate_corestrict_atPoint (coordinateMap S R C) c _ v

end ClassicalFPP.ABPTV.ReflectionPair
