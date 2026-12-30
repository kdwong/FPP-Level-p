import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryInductionEvaluation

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


/-- The action changes by the inducing differential on a common
compact type. A specified family of Lie algebra elements can be
evaluated before specializing the induced modules. -/
theorem parameterEvaluation_direction (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ₁ χ₂ : PairCharacter N.parabolicData.parabolicPair)
    (ζ : Module.Dual ℂ g)
    (hparabolic : ∀ X : N.parabolicData.parabolic,
      χ₂.differential X - χ₁.differential X = ζ X.val)
    (hζ : ∀ D, ζ (P.inclusion D) = 0)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    {T : Type u} (X : T → g) (a : T → ℂ) (ha : ∀ z, ζ (X z) = a z)
    (Z : Representations.{u} L)
    {U : Type u} [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ A U]
    (j₁ : letI := ((N.parameterFunctor χ₁ hP).obj Z).coaction
      Hom ℂ A U ((N.parameterFunctor χ₁ hP).obj Z).V)
    (j₂ : letI := ((N.parameterFunctor χ₂ hP).obj Z).coaction
      Hom ℂ A U ((N.parameterFunctor χ₂ hP).obj Z).V)
    (he : ∀ u : U, N.parameterEvaluation hP χ₁ Z (j₁ u) =
      N.parameterEvaluation hP χ₂ Z (j₂ u))
    (z : T) (u : U) :
    N.parameterEvaluation hP χ₂ Z (((N.parameterFunctor χ₂ hP).obj Z).action (X z) (j₂ u)) -
      N.parameterEvaluation hP χ₁ Z (((N.parameterFunctor χ₁ hP).obj Z).action (X z) (j₁ u)) =
      a z • N.parameterEvaluation hP χ₁ Z (j₁ u) := by
  rw [← ha z]
  exact N.parameterEvaluation_action_sub_of_matched_compact_maps hP Z
    (χ₁ := χ₁) (χ₂ := χ₂) j₁ j₂ he ζ hparabolic hζ hspan (X z) u

end ClassicalFPP.OrdinaryInduction.NormalizedData
