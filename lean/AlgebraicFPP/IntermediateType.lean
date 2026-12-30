import AlgebraicFPP.RelativeStages

/-! The original compact Levi type and the fine parameter occur
together on the intermediate constituent. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

open SectionFour

variable {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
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

open ABPTV RationalComodule

/-- For any containing grading one may retain the original lowest
Levi type while using the parameter selected by the projected grading.
Both assertions hold for the same irreducible Harish–Chandra module. -/
theorem intermediate_with_type :
    ∃ Y : Representations.{0} Q.leviPair, Y.IsHarishChandra ∧ Y.IsIrreducible ∧
      (Z).lowestType.Occurs Y.coaction ∧
      Q.HasLeviInfinitesimalCharacter Y (C.fineParameter I h23 - Q.rhoU) ∧
      Nonempty (ABPTV.BottomLayerSubquotient Q Y X) := by
  obtain ⟨Y,hY,hi,ho,hs,hb⟩ := C.relative_constituent I h23
  obtain ⟨p,hpar,hχ⟩ := C.relative_has_character I h23
  exact ⟨Y,hY,hi,ho,⟨p,hpar,hs.hasInfinitesimalCharacter hχ⟩,hb⟩

end ClassicalFPP.BottomLayerCartan
