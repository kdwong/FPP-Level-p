import AlgebraicFPP.RelativeLeviSubquotient
import AlgebraicFPP.RelativeHighestSubquotient
import AlgebraicFPP.NestedNormalizedQuotient

/-! Relative induction through a normalized subquotient of the inducing representation. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionFour.NestedNormalizedParabolicData
open RationalComodule Representations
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

local notation "R" => N.relative
local notation "Y" n:arg Z:arg => ((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z

/-- The selected coarse module remains a constituent after an
arbitrary extension of the fine inducing module to a normalized
coefficient in which it is a subquotient. -/
theorem lift_normalized_subquotient
    (hc : ∀ z : B₁, z*z = z → z = 0 ∨ z = 1)
    {U : Representations.{0} Q₁.leviPair} {Z : Representations.{0} Q₂.leviPair}
    (hz : Z.IsIrreducible) (hs : Representations.IsSubquotient Z (Y ((R).degree) U))
    {τ : LeviCompactType B₁} {ξ : C₁.Weight} (hτ : C₁.IsLeviLowest U τ ξ)
    {σ : LeviCompactType B₂} {ζ : C₂.Weight} (hσ : C₂.IsLeviLowest Z σ ζ)
    (hshift : ξ + C₁.noncompactShift = ζ + C₂.noncompactShift)
    {φ : Module.Dual ℂ Q₁.C.h} (hχ : Q₁.HasLeviInfinitesimalCharacter U φ) :
    N.relative.LiftsFromSubquotients Z U := by
  let T : Q₁.leviPair.Presentation := inferInstance
  letI := T.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B₁) :=
    FiniteDimensional.of_injective Q₁.leviPair.inclusion.toLinearMap T.injective
  intro V hV hU
  have hj (x : Q₁.l) : N.relative.projection (N.relativeLeviInParabolic x) = x :=
    (N.projection_eq (N.relativeLeviInParabolic x)).trans (Q₁.projection_levis x)
  obtain ⟨W,hw,⟨e⟩⟩ := N.relative.recover_subquotient hc N.relativeLeviInParabolic
    N.section_inclusion hj V hV U hU
  have h : Representations.IsSubquotient Z
      (N.relative.stage.induced N.relative.degree (N.relative.normalizedInflationFunctor.obj W)) :=
    N.relative_subquotient_of_subquotient C₁ C₂ hc hz hs hτ hσ hshift hχ hw
  exact h.of_isos (Iso.refl Z) ((N.relative.stage.derived N.relative.degree).mapIso
    (N.relative.stage.coinduction.mapIso e))

end SectionFour.NestedNormalizedParabolicData

end ClassicalFPP
