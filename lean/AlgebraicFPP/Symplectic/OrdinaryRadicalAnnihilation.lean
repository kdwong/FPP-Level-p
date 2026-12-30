import ClassicalFPP.OrdinaryInductionEvaluation

/-! Annihilation by a positive radical in normalized ordinary induction. -/

noncomputable section

open CategoryTheory TauCeti.Comodule

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L)

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)

local notation "W" => pairCharacterTwist χ (N.inflationFunctor.obj Z)

variable (X : N.parabolicData.parabolic) (hp : N.parabolicData.projection X = 0)
  (hc : ∀ η : PairCharacter N.parabolicData.parabolicPair, η.differential X = 0)

include hp hc

theorem fibre_annihilation (v : (W).V) : (W).action X v = 0 := by
  let z : Z.V := v
  let T := (Representations.restrictLieFunctor N.parabolicData.projection
    N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint).obj Z
  have hs : (N.inflationFunctor.obj Z).action X z =
      Z.action (N.parabolicData.projection X) z + N.halfDensity.differential X • z :=
    pairCharacterTwist_action N.halfDensity T X z
  refine (pairCharacterTwist_action χ (N.inflationFunctor.obj Z) X z).trans ?_
  refine (congrArg (fun y : Z.V ↦ y + χ.differential X • z) hs).trans ?_
  simp only [hp,hc,map_zero,LinearMap.zero_apply,zero_smul,zero_add]

theorem evaluation_annihilation (v : ((N.parameterFunctor χ hP).obj Z).V) :
    N.parameterEvaluation hP χ Z (((N.parameterFunctor χ hP).obj Z).action X.val v) = 0 := by
  refine (N.parameterEvaluation_action hP χ Z X v).trans ?_
  simp only [hp,hc,map_zero,LinearMap.zero_apply,zero_smul,zero_add]

end ClassicalFPP.OrdinaryInduction.NormalizedData
