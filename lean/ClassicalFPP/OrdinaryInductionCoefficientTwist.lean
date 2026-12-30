import ClassicalFPP.CharacterRestrictionTwist
import ClassicalFPP.ExternalOrdinaryInduction
import ClassicalFPP.PairCharacterPullbackSum

/-! Moving a Levi character into the actual normalized inducing coefficient. -/

noncomputable section
open CategoryTheory ClassicalFPP.SectionFour ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

attribute [local instance] LieRing.ofAssociativeRing
universe u
variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]

/-- Pulling a character back from the actual Levi and inserting it as
the induction parameter gives the same normalized induced joint module
as twisting the original Levi coefficient by that character. -/
def parameterInductionTwistIso (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter L) (Z : Representations.{u} L) :
    ((N.parameterFunctor (χ.pullbackAlong N.parabolicData.projection
      N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint) hP).obj Z) ≅
        (N.functor hP).obj (pairCharacterTwist χ Z) := by
  let E := PairCharacter.restrictionTwistIso N.parabolicData.projection
    N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint N.halfDensity χ Z
  let F := RationalCoinduction.lieCoinductionFunctor
    N.parabolicData.parabolic N.parabolicData.ambientPair N.parabolicData.parabolicPair
    N.parabolicData.ambient_bracket N.parabolicData.parabolic_adjoint
    N.parabolicData.parabolic_inclusion ⋙ Representations.zuckermanFunctor hP
      N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
  exact F.mapIso E

end ClassicalFPP.OrdinaryInduction.NormalizedData
