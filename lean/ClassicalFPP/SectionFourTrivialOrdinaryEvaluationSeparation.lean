import ClassicalFPP.OrdinaryCompactLeviRestriction
import ClassicalFPP.OrdinaryInductionAffineAction
import ClassicalFPP.PairTensor
import ClassicalFPP.SeparatingPointRestriction

noncomputable section

set_option quotPrecheck false

open WithConv Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour (PairCharacter)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u

variable {A B g l : Type u}
  [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : PairCoordinates A g} {L : PairCoordinates B l}
  (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (Z : GKModule.{u} L) (χ : PairCharacter N.parabolicData.parabolicPair)

local notation "S" => (N.parameterFunctor χ hP).obj Z

/-- Translates of inducing evaluation by a separating subgroup of
algebraic compact points separate the normalized standard module. -/
theorem parameterEvaluation_orbit_separating_of_points
    {K : Type*} [Group K] (p : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hp : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (x : (S).V)
    (hx : ∀ k, N.parameterEvaluation hP χ Z (atPoint (p k).ofConv (S).coaction x) = 0) :
    x = 0 := by
  exact N.parameterEvaluation_separating_compact_translates hP Z hspan p hp χ x hx

/-- The inducing evaluations at all algebraic compact points separate
the normalized standard module whenever those points separate coordinates. -/
theorem parameterEvaluation_orbit_separating
    (hA : AlgebraicPointsSeparate A)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (x : (S).V)
    (hx : ∀ k : WithConv (A →ₐ[ℂ] ℂ),
      N.parameterEvaluation hP χ Z (atPoint k.ofConv (S).coaction x) = 0) : x = 0 := by
  exact N.parameterEvaluation_orbit_separating_of_points hP Z χ
    (MonoidHom.id _) (fun a b h ↦ hA a b (fun f ↦ h (toConv f))) hspan x hx

end ClassicalFPP.OrdinaryInduction.NormalizedData
