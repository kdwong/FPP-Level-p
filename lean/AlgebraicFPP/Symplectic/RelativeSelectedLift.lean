import AlgebraicFPP.Symplectic.RelativeSelection
import AlgebraicFPP.NestedNormalizedSubquotient

/-! A subquotient presenting a finer inducing module still gives the
specified coarser constituent after normalized induction. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.Representations ClassicalFPP.RationalComodule
open Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B₁ B₂ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]
  (N : NestedNormalizedParabolicData Q₁ Q₂)
  {D : CompactWeightData P} (C₁ : BottomLayerCartan D Q₁) (C₂ : BottomLayerCartan D Q₂)

variable {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C₂ X)
  (Z₁ : ABPTV.CorrespondingLeviDatum C₁ X I.weight I.lambdaA)
  (Z₂ : ABPTV.CorrespondingLeviDatum C₂ X I.weight I.lambdaA)

theorem selected_lifts (h23 : ABPTV.Theorem23Statement P)
    (ha : C₁.IsLambdaA I.weight I.lambdaA) (hc₁ : C₁.ContainsLambdaAParabolic I.lambdaA)
    (hB : ∀ z : B₁, z*z = z → z = 0 ∨ z = 1) :
    N.relative.LiftsFromSubquotients Z₂.inducing Z₁.inducing := by
  have hs := N.selected_relative C₁ C₂ I Z₁ Z₂ h23 ha hc₁
  exact N.lift_normalized_subquotient C₁ C₂ hB Z₂.irreducible hs.1 Z₁.lowest Z₂.lowest
    (Z₁.weight_shift.symm.trans Z₂.weight_shift) Z₁.character

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
