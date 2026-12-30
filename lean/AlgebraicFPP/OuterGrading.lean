import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.Singularization
import AlgebraicFPP.FineParameter

/-! A coarsening of the original grading contains the parabolic
of the projected weight. Its selected constituent is formed at
the same infinitesimal parameter on the full Cartan. -/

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

open ABPTV

/-- A selected constituent at each intermediate grading suffices to
realize every proper coarsening with its prescribed parameter. -/
theorem outerStages_of_intermediate
    {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
    (h23 : ABPTV.Theorem23Statement P)
    (hmid : ∀ {B' : Type} [CommRing B'] [HopfAlgebra ℂ B'] {Q' : ProperThetaStableParabolic P B'}
      [Q'.ambientPair.Presentation] (C' : BottomLayerCartan D Q')
      (I' : ABPTV.BottomLayerInput C' X),
      ∃ Z' : ABPTV.SelectedCohomologicalDatum Q' X,
        Z'.parameter + Q'.rhoU = C'.fineParameter I' h23) :
    SectionSix.SingularizationAt X Q (C.fineParameter I h23) := by
  intro H hr hre hle hp
  obtain ⟨b,hb,hnb,he⟩ := C.dominant_grading H hr hre
    (fun α hα ↦ hle α (Q.adapted α hα)) hp
  let U := C.projectedParameterParabolic b hb hnb
  let T := C.atWeight b hb hnb
  have hc : T.ContainsLambdaAParabolic I.lambdaA := by
    refine C.atWeight_contains_of_sign I.lambdaA b hb hnb ?_
    intro α hα
    have ht := hle α (I.contains α hα)
    rw [← he,C.projectedParameterCompactGrading_root,Complex.ofReal_re] at ht
    exact ht
  obtain ⟨Z,hZ⟩ := hmid T (C.onGrading b hb hnb I hc)
  refine ⟨_,inferInstance,inferInstance,U,inferInstance,Z,rfl,he,?_⟩
  exact hZ.trans (C.fineParameter_onGrading I h23 b hb hnb hc)

end ClassicalFPP.BottomLayerCartan
