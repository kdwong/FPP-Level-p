import ClassicalFPP.SectionSixCompactCorrection
import AlgebraicFPP.OrthogonalTwistLift

/-! Symmetry of a normalized induction under a change of orthogonal frame. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open Representations OrdinaryInduction CategoryTheory SectionFour
set_option quotPrecheck false
section Transport
variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P M)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} M)

local notation "p" => N.parabolicData.parabolic
local notation "r₀" => N.parabolicData.compact.coordinate
local notation "S" => (N.parameterFunctor χ hP).obj Z
local notation "W" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "ev" => N.parameterEvaluation hP χ Z
local notation "pt" => WithConv (A →ₐ[ℂ] ℂ)

variable (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : Function.Involutive θ)
  (hi : θ.toLieHom.comp P.inclusion = P.inclusion)
  (ha : (θ.toLieHom.toLinearMap.rTensor A).comp P.adjoint.coact =
    P.adjoint.coact.comp θ.toLieHom.toLinearMap)

include hθ hi ha in
/-- A compact conjugate of the involution preserving the parabolic
and the normalized inducing coefficient gives an isomorphism to
the twisted standard module. No irreducibility of the induction
or regularity of its parameter is required. -/
theorem induction_twist_of_conjugacy
    (hB : AlgebraicPointsSeparate B) (k : pt) (j : (p) ≃ₗ⁅ℂ⁆ (p))
    (hj : ∀ x, atPoint k.ofConv P.adjoint (θ x.val) = (j x).val)
    (β : (B →ₐ[ℂ] ℂ) ≃ (B →ₐ[ℂ] ℂ))
    (hβ : ∀ q, k * WithConv.toConv (q.comp (r₀).toAlgHom) =
      WithConv.toConv ((β q).comp (r₀).toAlgHom) * k)
    (U : (W).V ≃ₗ[ℂ] (W).V)
    (hU : ∀ x z, U ((W).action (j x) z) = (W).action x (U z))
    (hK : ∀ q z, U (atPoint (β q) (W).coaction z) = atPoint q (W).coaction (U z)) :
    TwistInvariant (S) θ :=
  evaluation_twist_of_conjugacy (p) (r₀) (S) (W) (ev)
    (N.parameterEvaluation_intertwinesRestriction hP χ Z)
    (N.parameterEvaluation_existsUnique_lift hP χ Z)
    θ hθ hi ha hB k j hj β hβ U hU hK

end Transport
end ClassicalFPP.SectionSix
