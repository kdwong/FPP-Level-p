import ClassicalFPP.OrdinaryInductionEvaluation

noncomputable section

open CategoryTheory

set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false

namespace ClassicalFPP.SectionFour

section Evaluation

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]

/-- A normalized standard module together with its evaluation in the inducing coefficient. -/
def evaluatedNormalizedInduction (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L) :
    Σ S : Representations.{0} P, S.V →ₗ[ℂ] Z.V :=
  ⟨(N.parameterFunctor χ hP).obj Z, N.parameterEvaluation hP χ Z⟩

end Evaluation

end ClassicalFPP.SectionFour
