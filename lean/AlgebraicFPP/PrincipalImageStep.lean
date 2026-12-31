import SharedGK.Modules.Basic
import AlgebraicFPP.ProjectedImageData

/-! Images of the inducing modules at successive projections. -/

set_option Elab.async false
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


variable (X : HC.{0} ρP.pair) (h23 : ABPTV.Theorem23Statement P)

variable {X h23} {V : Type} {μ : CompactType A₀} {w u : C.Weight}


theorem image_data_of_parabolic
    (S : ∀ h : LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀), (Module.Dual ℂ h → V) → Prop)
    (M : ImageConditions P V)
    (step : ∀ {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
      (U : ProperThetaStableParabolic P B') [U.ambientPair.Presentation]
      (T : BottomLayerCartan D U) (I : ABPTV.BottomLayerInput T X),
        I.lowestType = μ → I.weight = w → T.compactGrading = T.projectedParameterCompactGrading u →
        ∀ f, S U.C.h f → M U (I.selectedLevi h23).parameter
          (f ((I.selectedLevi h23).parameter + U.rhoU)))
    (v : Module.Dual ℂ Q.C.h → V) (hv : S Q.C.h v) :
    C.ProjectedImageData X h23 μ w u (@M) v := by
  unfold ProjectedImageData
  intro z hz nz T hu nu I hμ hw _
  exact step (T.projectedParameterParabolic u hu nu) (T.atWeight u hu nu)
    I hμ hw (T.atWeight_grading u hu nu u).symm v hv

#print axioms image_data_of_parabolic
end ClassicalFPP.BottomLayerCartan
