import ClassicalFPP.OrdinaryCompactLeviRestriction
import ClassicalFPP.SectionFourTrivialAlgebraicFactors

noncomputable section

open CategoryTheory Representation
open ClassicalFPP.RationalComodule

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)

local notation "S" => ((N.parameterFunctor χ hP).obj Z)
local notation "K" => WithConv (A →ₐ[ℂ] ℂ)
local notation "π" => pointRepresentation (S).coaction

/-- On an actual normalized algebraic standard module, the wall
restriction identity and injectivity on the contributing local compact
constituents imply injectivity on the ambient multiplicity. -/
theorem parameterWallFactor_injective_of_restriction
    (hA : AlgebraicPointsSeparate A)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    {F T U V J : Type u} [Group J]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup T] [Module ℂ T]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A F) (i : J →* K)
    (π' : Representation ℂ K T) (ρ : Representation ℂ J U) (ρ' : Representation ℂ J V)
    [IsSemisimpleRepresentation ((pointRepresentation c).comp i)]
    (R : IntertwiningMap ((π).comp i) ρ) (R' : IntertwiningMap (π'.comp i) ρ')
    (A₀ : (π).IntertwiningMap π') (B₀ : ρ.IntertwiningMap ρ')
    (ε₀ : U →ₗ[ℂ] Z.V) (heval : ε₀.comp R.toLinearMap = N.parameterEvaluation hP χ Z)
    (hKS : ∀ s, R' (A₀ s) = B₀ (R s))
    (hlocal : ∀ (f : IntertwiningMap ((pointRepresentation c).comp i) ρ)
      (W : Subrepresentation ((pointRepresentation c).comp i)), IsAtom W →
        (∃ x ∈ W.toSubmodule, f x ≠ 0) → ∃ x ∈ W.toSubmodule, B₀ (f x) ≠ 0) :
    Function.Injective (IntertwiningMap.llcomp (pointRepresentation c) (π) π' A₀) :=
  compactWallFactor_injective_of_restriction i (pointRepresentation c) (π) π' ρ ρ'
    R R' A₀ B₀ (N.parameterEvaluation hP χ Z) ε₀ heval
    (N.parameterEvaluation_pointMap_eq_zero hP χ Z hA hspan c) hKS hlocal

end ClassicalFPP.OrdinaryInduction.NormalizedData
