import SharedGK.Modules.Basic
import AlgebraicFPP.SelectedFineImages

/-! Images of the inducing modules at successive projections. -/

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

/-- The image property is required for each permissible intermediate
grading and each inducing module on the projection at the given weight. -/
def ProjectedImageData (X : HC.{0} ρP.pair) (h23 : ABPTV.Theorem23Statement P)
    (μ : CompactType A₀) (w u : C.Weight) (M : ImageConditions P V)
    (v : Module.Dual ℂ Q.C.h → V) : Prop :=
  ∀ (z : C.Weight) (hz : C.Dominant (fun _ ↦ True) z) (hnz : z ≠ 0),
      let T := C.atWeight z hz hnz
      ∀ (hu : T.Dominant (fun _ ↦ True) u) (hn : u ≠ 0)
        (I : ABPTV.BottomLayerInput (T.atWeight u hu hn) X),
        I.lowestType = μ → I.weight = w → I.lambdaA = u →
        let ξ := (I.selectedLevi h23).parameter
        let U := T.projectedParameterParabolic u hu hn
        M U ξ (v (@Add.add (Module.Dual ℂ Q.C.h) inferInstance ξ U.rhoU))

/-- The prescribed images give the assertion on each selected parameter. -/
theorem of_projected_image_data
    (S : V → Prop) (M : ImageConditions P V)
    (step : ∀ {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
      (U : ProperThetaStableParabolic P B') [U.ambientPair.Presentation]
      (T : BottomLayerCartan D U) (I : ABPTV.BottomLayerInput T X),
      I.lowestType = μ → I.weight = w → T.compactGrading = T.projectedParameterCompactGrading u →
        ∀ y, M U (I.selectedLevi h23).parameter y → S y)
    (v : Module.Dual ℂ Q.C.h → V)
    (images : C.ProjectedImageData X h23 μ w u (@M) v)
    {ψ : Module.Dual ℂ Q.C.h} (h : C.SelectedAtProjection X h23 μ w u ψ) : S (v ψ) :=
  C.of_selected_projection_images (X := X) (h23 := h23) (μ := μ) (w := w)
    (u := u) S (@M) step v images h

end ClassicalFPP.BottomLayerCartan
