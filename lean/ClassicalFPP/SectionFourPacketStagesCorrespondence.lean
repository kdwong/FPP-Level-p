import AlgebraicFPP.Symplectic.RelativeRecovery
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourRelativeLowestTypeCorrespondence

noncomputable section
open Langlands.HarishChandra
open CategoryTheory LieAlgebra
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]

/-- The actual normalized middle-degree induction subquotient relation. -/
def GlobalInductionSubquotient (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
    (Z : Representations.{u} Q.leviPair) (X : Representations.{u} P.pairCoordinates) : Prop :=
  Representations.IsSubquotient X (Q.rightCohomologicalInduction Q.degree Z)

variable {B₁ B₂ : Type u} [CommRing B₁] [HopfAlgebra ℂ B₁]
  [CommRing B₂] [HopfAlgebra ℂ B₂]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation] {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]
  {C₁ : BottomLayerCartan D Q₁} {C₂ : BottomLayerCartan D Q₂}

/-- The ambient lowest type determines the fine inducing module from
the relative subquotient relation. -/
theorem selectedFine_iso_relative_inducing
    (N : NestedNormalizedParabolicData Q₁ Q₂)
    {X : HC.{u} ρP.pair}
    {μ α : C₁.Weight} (δ : CompactType A₀) (hX : (ABPTV.inCoordinates ρP X).IsIrreducible)
    (hδ : D.IsLowest (ABPTV.inCoordinates ρP X).coaction δ) (hμ : D.IsHighestWeight δ μ)
    (ha : C₁.IsLambdaA μ α)
    (hc₁ : C₁.ContainsLambdaAParabolic α) (_hc₂ : C₂.ContainsLambdaAParabolic α)
    (Z₁ : ABPTV.CorrespondingLeviDatum C₁ X μ α) (Z₂ : ABPTV.CorrespondingLeviDatum C₂ X μ α)
    (W : Representations.{u} Q₁.leviPair)
    (hW : InLeviAdmissiblePacket C₁ (α - Q₁.rhoU.comp C₁.includeCompact) W)
    (hs : RelativePacketSubquotient N C₂ (α - Q₂.rhoU.comp C₂.includeCompact) W Z₂.inducing) :
    Nonempty (Z₁.inducing ≅ W) := by
  exact N.recover_inducing C₁ C₂ δ hX hδ hμ ha hc₁ Z₁ Z₂ W hW hs.1

end ClassicalFPP.SectionFour
