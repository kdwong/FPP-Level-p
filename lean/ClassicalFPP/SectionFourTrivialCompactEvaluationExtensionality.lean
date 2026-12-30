import ClassicalFPP.OrdinaryCompactEvaluation
import ClassicalFPP.RationalComoduleHomSpace

noncomputable section

open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour

set_option autoImplicit false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

/-- Two compact intertwiners into a normalized induction agree if their
inducing evaluations agree on every vector. -/
theorem parameterEvaluationCompactHom_ext
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]
    (N : OrdinaryInduction.NormalizedData P Q)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} Q)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    {V : Type} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ A V)
    (f₁ f₂ : homSpace c ((N.parameterFunctor χ hP).obj Z).coaction)
    (h : ∀ v, N.parameterEvaluation hP χ Z (f₁ v) = N.parameterEvaluation hP χ Z (f₂ v)) :
    f₁ = f₂ := by
  letI := c
  letI : TauCeti.Comodule ℂ B V :=
    TauCeti.Comodule.Corestrict N.parabolicData.compact.coordinate.toCoalgHom
  letI := (pairCharacterTwist χ (N.inflationFunctor.obj Z)).coaction
  let E := N.parameterEvaluationCompactHom hP χ Z c
  have hE : Function.Injective E := N.parameterEvaluationCompactHom_injective hP χ Z hspan c
  have hEq : E f₁ = E f₂ := TauCeti.Comodule.Hom.ext h
  exact hE hEq

end ClassicalFPP.OrdinaryInduction.NormalizedData
