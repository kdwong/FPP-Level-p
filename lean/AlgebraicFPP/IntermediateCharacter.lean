import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.FineParameter
import AlgebraicFPP.RelativeSelection
import AlgebraicFPP.SelectedStage
import ClassicalFPP.RightCohomologicalSubquotientCharacter
import ClassicalFPP.SectionFourZuckermanCentralAction

/-! The character of the intermediate representation passes to
the specified irreducible constituent, and hence to a subquotient
in the Harish–Chandra category. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 275000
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

private theorem selected_of_subquotient
    {W Y : Representations.{0} Q.leviPair} (lam : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter W lam)
    (hY : Y.IsHarishChandra) (hi : Y.IsIrreducible)
    (hs : Representations.IsSubquotient Y W) (S : ABPTV.BottomLayerSubquotient Q Y X) :
    ∃ Z' : ABPTV.SelectedCohomologicalDatum Q X, Z'.parameter = lam := by
  obtain ⟨p,hp',hχ'⟩ := hχ
  have h' : Q.HasLeviInfinitesimalCharacter Y lam :=
    ⟨p,hp',hs.hasInfinitesimalCharacter hχ'⟩
  exact ⟨⟨Y,lam,hY,hi,h',S.source,S.inclusion,S.quotient,S.injective,S.surjective⟩,rfl⟩

theorem intermediate_of_character (lam : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter (M) lam) :
    ∃ Z' : ABPTV.SelectedCohomologicalDatum Q X, Z'.parameter = lam := by
  obtain ⟨Y,hY,hi,_,hs,⟨S⟩⟩ := C.relative_constituent I h23
  exact selected_of_subquotient lam hχ hY hi hs S

end ClassicalFPP.BottomLayerCartan
