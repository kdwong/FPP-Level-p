import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SelectedParameter

/-! Relative selection of the fine inducing module before restriction to a simple ideal. -/
set_option Elab.async false
set_option quotPrecheck false
noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan
open RationalComodule Representations

private theorem replace_first {B g : Type} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
    {Z₀ J₀ T : Representations.{0} P} (hs : J₀.IsSubquotient T) (e : Z₀ ≅ J₀) :
    Z₀.IsSubquotient T := by
  obtain ⟨V,i,q,hi,hq⟩ := hs
  exact ⟨V,i,q ≫ e.inv,hi,(surjective_of_epi e.inv).comp hq⟩

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q) {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
  (h23 : ABPTV.Theorem23Statement P)

local notation "hNZ" => C.ne_zero_of_containsLambdaAParabolic I.lambdaA I.contains
local notation "hc" => C.projectedParameterCompactStabilizer_connected I.lambdaA
local notation "hp" => C.projectedParameterCompactStabilizer_pointsSeparate_of_connected I.lambdaA hc
local notation "Q₁" => C.projectedParameterParabolic I.lambdaA I.projection.2.1 hNZ
local notation "C₁" => C.atWeight I.lambdaA I.projection.2.1 hNZ
local notation "N" => C.projectedNestedParabolic I.lambdaA I.projection.2.1 hNZ I.contains hp hc
local notation "R" => (N).relative
local notation "J" => C.atProjection I
local notation "A" => (J).selectedLevi h23
local notation "Z" => I.selectedLevi h23
local notation "M" => ((R).rightInductionFunctor Q.levi_preservesBracket (R).degree).obj (A).inducing


def IsRelativeCorrespondent : Prop := IsSubquotient (Z).inducing (M)


private theorem relative_subquotient (T : Representations.{0} Q.leviPair)
    (hT : Q.HasLeviInfinitesimalCharacter T (C.fineParameter I h23 - Q.rhoU))
    (hY₀ : ∃ Y : Representations.{0} Q.leviPair, Y.IsHarishChandra ∧ Y.IsIrreducible ∧
      (Z).lowestType.Occurs Y.coaction ∧ Representations.IsSubquotient Y T ∧
      Nonempty (ABPTV.BottomLayerSubquotient Q Y X)) :
    IsSubquotient (Z).inducing T := by
  obtain ⟨Y,hY,hi,ho,hs,⟨S⟩⟩ := hY₀
  obtain ⟨p,hpp,hχ⟩ := hT
  have hYχ : Q.HasLeviInfinitesimalCharacter Y (C.fineParameter I h23 - Q.rhoU) :=
    ⟨p,hpp,hs.hasInfinitesimalCharacter hχ⟩
  obtain ⟨e⟩ := C.inducing_unique_of_occurrence I (Z) Y hi ho S _ hYχ hY
  exact replace_first hs e

attribute [local irreducible] SectionFour.RelativeNormalizedInductionData.rightInductionFunctor

set_option maxHeartbeats 70000 in
theorem relative_correspondent : IsSubquotient (Z).inducing (M) :=
  C.relative_subquotient I h23 _ (C.relative_has_character I h23) (C.relative_constituent I h23)

#print axioms relative_correspondent
end ClassicalFPP.BottomLayerCartan
