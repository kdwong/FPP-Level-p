import ClassicalFPP.OrdinaryInductionEvaluation

/-! Eigenvalues on the fibre of normalized induction. -/

noncomputable section
open ClassicalFPP.SectionFour TauCeti.Comodule

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u
variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P L)

theorem parameterFibre_scalar (χ : PairCharacter N.parabolicData.parabolicPair)
    (Z : Representations.{u} L) (Y : N.parabolicData.parabolic) (c d : ℂ)
    (hc : ∀ z : Z.V, Z.action (N.parabolicData.projection Y) z +
      (N.halfDensity.differential Y + χ.differential Y) • z = c • z)
    (he : c = d) (z : Z.V) :
    (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action Y z = d • z :=
  (N.parameterFibre_action χ Z Y z).trans ((hc z).trans
    (congrArg (fun t : ℂ ↦ t • z) he))

end ClassicalFPP.OrdinaryInduction.NormalizedData
