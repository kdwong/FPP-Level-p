import SharedGK.Modules.Basic
import ClassicalFPP.SectionEightRefinedConstituent
import ClassicalFPP.SectionEightComponentInducing
import AlgebraicFPP.SelectedRealParameter

/-! Transport of the labelled inducing character to a refinement. -/
noncomputable section

open Langlands.HarishChandra Langlands.RealCoveringGroups LieAlgebra CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 165000

namespace ClassicalFPP.SectionEight.StarCoordinates

open ABPTV SectionFour SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  [R : P.pairCoordinates.Presentation] {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (S : Sites (Fin n))

/-- Compatible normalized parameters give the same inducing character on
the component under refinement of the parabolic. -/
theorem refined_constituent_of_normalized_restrictions
    {B₀ B₁ B₂ : Type} [CommRing B₀] [HopfAlgebra ℂ B₀]
    [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
    {Q₀ : ProperThetaStableParabolic P B₀} [Q₀.ambientPair.Presentation]
    {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
    {Q₂ : ProperThetaStableParabolic P B₂}
    (V₀ : BottomLayerCartan D Q₀) (V₁ : BottomLayerCartan D Q₁) (V₂ : BottomLayerCartan D Q₂)
    (Z : Representations.{0} Q₀.leviPair) (M : NestedNormalizedParabolicData Q₁ Q₀)
    {X : HC.{0} R.pair} {μ lambda : Module.Dual ℂ D.h}
    (W : CorrespondingLeviDatum V₁ X μ lambda)
    (a : ℝ) (ha : 0 < a) (u : ℝ)
    (B : UnitaryBlockDatum (contentLevelIndexSet S.unitaryGrade a).card
      (contentLevelIndexSet S.unitaryGrade (-a)).card)
    (hB : B.IsValid) (ξ ν : Module.Dual ℂ D.h)
    (hξ : ξ + 2 • V₀.leviRhoCompact = C.weight S.val - 2 • (Q₀.rhoU.comp V₀.includeCompact))
    (hw : B.lowestWeight = C.componentWeight S a ξ u)
    (hχ : B.LabelledCharacter (C.componentParameter S a ν u))
    (hg₀ : V₀.compactGrading = C.diagonalElement S.unitaryGrade)
    (hg₁ : V₁.compactGrading = C.diagonalElement (S.componentGrade a))
    (hg₂ : V₂.compactGrading = C.diagonalElement S.signedContent)
    (φ : Module.Dual ℂ Q₂.C.h) (hφ : φ ∈ Q₂.C.rootSystem.rootSpan ℝ)
    (hr : W.parameter ∈ Q₁.C.rootSystem.rootSpan ℝ)
    (h₀ : (φ + Q₂.rhoU).comp V₂.includeCompact = ν + Q₀.rhoU.comp V₀.includeCompact)
    (h₁ : (φ + Q₂.rhoU).comp V₂.includeCompact = (W.parameter + Q₁.rhoU).comp V₁.includeCompact)
    (hLambda : lambda = realCoordinateWeightMap C.basis S.signedContent)
    (hshift : W.lowestWeight + 2 • V₁.leviRhoCompact =
      C.weight S.val - 2 • (Q₁.rhoU.comp V₁.includeCompact))
    (hs : Representations.IsSubquotient Z
      ((M.relative.rightInductionFunctor Q₀.levi_preservesBracket M.relative.degree).obj W.inducing)) :
    C.RefinedConstituent (Q := Q₀) S a Z u B := by
  have hi := C.component_inducing V₀ S hg₀ a ha V₂ hg₂ φ ξ ν hξ h₀ u B hB hw hχ hφ
  have hc := C.refined_inducing V₁ S a hg₁ V₂ hg₂ φ W.parameter h₁ ha u B hi
  exact ⟨B₁, inferInstance, inferInstance, Q₁, inferInstance, V₁, M, W.inducing, W.lowestType,
    W.lowestWeight, W.parameter, hg₁, W.irreducible, W.harishChandra, W.lowest, hLambda ▸ W.levi_lambda,
    hshift, W.character, hr, hc, hs⟩

end ClassicalFPP.SectionEight.StarCoordinates
