import AlgebraicFPP.HCProjectedRelativeInducingType
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.GradedCartan

/-! The inducing module is fixed at the parabolic of the projected
parameter. Its relative induction has a constituent whose outer
induction contains the given representation. -/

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

open CategoryTheory SectionFour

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

private theorem projected_unique (Y : Representations.{0} P.pairCoordinates)
    (hY : Y.IsIrreducible) (ho : I.lowestType.Occurs Y.coaction)
    (hs : Representations.IsSubquotient Y
      ((Q₁).rightCohomologicalInduction (Q₁).degree (A).inducing)) :
    Nonempty ((ABPTV.inCoordinates ρP X) ≅ Y) :=
  (h23.1 _ X D (Q₁) (C₁) I.lowestType I.weight I.lambdaA
    I.irreducible I.lowest I.highest (J).projection (J).contains).choose_spec.2.2.2 Y hY hs ho

private theorem relative_grading (x : (M).V) :
    (M).action Q.gradingInLevi x = (Z).lowestWeight C.compactGrading • x := by
  let : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  have hs := C.projectedParameterRadical_split I.lambdaA I.projection.2.1 hNZ I.contains
  have hu : Q.u ≤ (Q₁).u := by
    change Q.u.toSubmodule ≤ (Q₁).u.toSubmodule
    rw [hs]
    exact le_sup_left
  have ht := NestedNormalizedParabolicData.noncompactShift_eq_on_outerGrading (C₁) C hu hs
  have hw : (A).lowestWeight C.compactGrading = (Z).lowestWeight C.compactGrading := by
    have he := LinearMap.congr_fun ((A).weight_shift.symm.trans (Z).weight_shift) C.compactGrading
    change (A).lowestWeight C.compactGrading + (C₁).noncompactShift C.compactGrading =
      (Z).lowestWeight C.compactGrading + C.noncompactShift C.compactGrading at he
    rw [ht] at he
    exact add_right_cancel he
  exact ((N).relativeRightInduction_gradingInOuterLevi (C₁) C (A).inducing
    (A).parameter (A).character (A).lowestType (A).lowestWeight (A).lowest.2.1
    (A).lowest.1 (R).degree x).trans (congrArg (fun s : ℂ ↦ s • x) hw)

/-- A single choice of the fine constituent suffices at every
intermediate parabolic containing the parabolic of the projection. -/
theorem relative_constituent :
    ∃ Y : Representations.{0} Q.leviPair, Y.IsHarishChandra ∧ Y.IsIrreducible ∧
      (Z).lowestType.Occurs Y.coaction ∧ Representations.IsSubquotient Y (M) ∧
      Nonempty (ABPTV.BottomLayerSubquotient Q Y X) := by
  have hδ : D.IsHighestWeight I.lowestType ((Z).lowestWeight + C.noncompactShift) :=
    (Z).weight_shift ▸ I.highest
  exact C.exists_projectedRelativeInducingSubquotient_hc I.lambdaA I.projection.2.1 I.contains
    (A).inducing (A).harishChandra (A).parameter (A).character I.lowestType (Z).lowestType
    (Z).lowestWeight hδ (Z).lowest.2.1 (A).realization I.lowest.1
    (C.relative_grading I h23) (C.projected_unique I h23)

end ClassicalFPP.BottomLayerCartan
