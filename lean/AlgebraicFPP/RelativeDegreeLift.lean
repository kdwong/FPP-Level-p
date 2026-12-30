import AlgebraicFPP.CentralTangentQuotient
import AlgebraicFPP.RelativeSelectedSubobject
import AlgebraicFPP.Symplectic.NestedQuotient
import ClassicalFPP.BottomLayerGradingScalar

/-! The selected constituent of a fine subquotient under concentration of the coarser type. -/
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

open private ClassicalFPP.SectionFour.NestedNormalizedParabolicData.relativeCoinduction_epi
  from AlgebraicFPP.Symplectic.NestedQuotient

include C₁ C₂ in
/-- A selected constituent transfers from a subquotient of the fine
coefficient if its occurrence at the given grading is confined to the
middle degree. Only the fine subquotient must have a grading scalar. -/
theorem relative_selected_of_degree
    (hc : ∀ z : B₁, z*z = z → z = 0 ∨ z = 1)
    {U V : Representations.{0} Q₁.leviPair} {Z : Representations.{0} Q₂.leviPair}
    (hz : Z.IsIrreducible) (s : ℂ) (hu : ∀ v, U.action Q₁.gradingInLevi v = s • v)
    (hs : Representations.IsSubquotient Z (Y ((R).degree) U))
    (hd : ∀ W : Representations.{0} Q₁.leviPair,
      (∀ w, W.action Q₁.gradingInLevi w = s • w) →
      ∀ n, Representations.IsSubquotient Z (Y n W) → n = (R).degree)
    (hUV : Representations.IsSubquotient U V) :
    Representations.IsSubquotient Z (Y ((R).degree) V) := by
  let T : Q₁.leviPair.Presentation := inferInstance
  letI := T.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B₁) :=
    FiniteDimensional.of_injective Q₁.leviPair.inclusion.toLinearMap T.injective
  have hcentral (x : Q₁.l) : ⁅Q₁.gradingInLevi,x⁆ = 0 :=
    Subtype.ext (Q₁.grading_centralizes_levi x)
  obtain ⟨W,p,hp,hw,h⟩ := central_tangent_quotient hc C₁.levi_isLinearlyReductive
    (C₁.tangent C₁.compactGrading) Q₁.gradingInLevi C₁.levi_inclusion_tangent_compactGrading
    hcentral s hu hUV
  obtain ⟨L,i,q,hi,hq⟩ := h
  have hl := N.relative_subquotient_of_quotient C₁ C₂ hz q hq hs
  let I := CompactHecke.normalizedLeftIntegral C₁.leviPoints C₁.levi_isLinearlyReductive
  have hepi := ClassicalFPP.SectionFour.NestedNormalizedParabolicData.relativeCoinduction_epi
    N C₁.leviPoints I.val I.property.1 I.property.2
  apply N.relative_subquotient_of_quotient C₁ C₂ hz p hp
  apply (R).rightInduction_selected_subobject Q₂.levi_preservesBracket hepi i hi hz (R).degree hl
  intro W' f hf n hn h'
  have hw' (w : W'.V) : W'.action Q₁.gradingInLevi w = s • w := by
    obtain ⟨v,rfl⟩ := hf w
    rw [← (morphism_intertwines f).1]
    change linearMap f (W.action Q₁.gradingInLevi v) = _
    rw [hw,map_smul]
  have := hd W' hw' n h'
  omega

end SectionFour.NestedNormalizedParabolicData

end ClassicalFPP
