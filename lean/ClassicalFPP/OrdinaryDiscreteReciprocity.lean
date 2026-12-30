import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryCohomologicalComparison
import ClassicalFPP.SectionFourRelativeInductionReciprocity
import ClassicalFPP.SectionThreeRealization

/-! Degree-zero Frobenius reciprocity for the twisted discrete coefficient. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.ComparisonData

open SectionFour

private def targetHomAddEquiv {C : Type*} [Category C] [Preadditive C]
    (X : C) {Y Z : C} (h : Y = Z) : (X ⟶ Y) ≃+ (X ⟶ Z) := by
  subst Z
  exact AddEquiv.refl _

section DegreeZero
universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (D : RelativeNormalizedInductionData P L)

private def degreeZeroRelativeHom
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hz : D.degree = 0) (Y : Representations.{u} P) (Z : Representations.{u} L) :
    (Y ⟶ (D.rightInductionFunctor hP D.degree).obj Z) ≃+
      (D.parabolicRestrictionFunctor.obj Y ⟶ D.normalizedInflationFunctor.obj Z) :=
  (targetHomAddEquiv Y (congrArg (fun q ↦ (D.rightInductionFunctor hP q).obj Z) hz)).trans
    (D.rightInductionZeroHomEquiv hP Y Z)

end DegreeZero

universe u

variable {A₀ B C E g₀ m h a : Type u}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [CommRing E] [HopfAlgebra ℂ E]
  [LieRing m] [LieAlgebra ℂ m] [LieRing h] [LieAlgebra ℂ h]
  [AddCommGroup a] [Module ℂ a]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]

variable {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {M : GKCoordinates C m} [M.Presentation]
  {H : GKCoordinates E h} [H.Presentation] (D : ComparisonData Q M H a)

variable (hz : D.cartan.degree = 0) (τ : PairCharacter H)
  (γ : Representations.{u} H) (Y : Representations.{u} M)

include hz in
def discreteCoefficientHomEquiv :
    (Y ⟶ D.discreteCoefficient τ γ) ≃+
      (D.cartan.parabolicRestrictionFunctor.obj Y ⟶
        D.cartan.normalizedInflationFunctor.obj (pairCharacterTwist τ γ)) :=
  degreeZeroRelativeHom D.cartan D.leviBracket hz Y (pairCharacterTwist τ γ)

include hz in
theorem discreteCoefficient_iso_of_functional
    (hY : Y.IsIrreducible) (hI : (D.discreteCoefficient τ γ).IsIrreducible)
    (f : D.cartan.parabolicRestrictionFunctor.obj Y ⟶
      D.cartan.normalizedInflationFunctor.obj (pairCharacterTwist τ γ))
    (hf : f ≠ 0) : Nonempty (Y ≅ D.discreteCoefficient τ γ) := by
  let e := D.discreteCoefficientHomEquiv hz τ γ Y
  let F := e.symm f
  have hF : F ≠ 0 := fun he ↦ hf (e.symm.injective (he.trans (map_zero e.symm).symm))
  exact ⟨SectionThree.irreduciblePairComparisonIso hY hI F hF⟩

end ClassicalFPP.OrdinaryInduction.ComparisonData
