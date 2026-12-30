import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.IntermediateCharacter
import AlgebraicFPP.NestedCharacter
import AlgebraicFPP.OuterGrading

/-! Induction in stages for the infinitesimal character selected
at the parabolic of the projected weight. -/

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

/-- On the outer Levi the parameter is the fixed full parameter
minus the half-sum of the roots of its nilradical. -/
theorem relative_has_character :
    Q.HasLeviInfinitesimalCharacter (M) (C.fineParameter I h23 - Q.rhoU) := by
  exact (N).relativeInduction_character C (A).inducing (A).parameter (A).character (R).degree

/-- Every proper coarsening realizes a simple intermediate Harish–Chandra
module with the same shifted Cartan parameter. -/
theorem outerStages :
    SectionSix.SingularizationAt X Q (C.fineParameter I h23) := by
  apply C.outerStages_of_intermediate I h23
  intro B' _ _ Q' _ C' I'
  obtain ⟨W,hW⟩ := C'.intermediate_of_character I' h23 _ (C'.relative_has_character I' h23)
  exact ⟨W,by rw [hW,sub_add_cancel]⟩

end ClassicalFPP.BottomLayerCartan
