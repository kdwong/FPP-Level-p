import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SelectedParameter
import AlgebraicFPP.FineParameter

/-! Agreement of the two shifted parameters on the compact Cartan. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 3400

namespace ClassicalFPP.BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

/-- Moving to a finer grading leaves the shifted inducing functional on the
compact Cartan unchanged. -/
theorem selected_at_two_gradings
    {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
    (w : C.Weight) (hw : C.Dominant (fun _ ↦ True) w) (hn : w ≠ 0)
    (hc : (C.atWeight w hw hn).ContainsLambdaAParabolic I.lambdaA)
    (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0)
    (ht : (C.atWeight y hy hny).ContainsLambdaAParabolic I.lambdaA) :
    let V := C.atWeight w hw hn
    let T := C.atWeight y hy hny
    let W := T.selectedAtFineParameter (C.onGrading y hy hny I ht) h23
    ∀ H, (W.parameter + (C.projectedParameterParabolic y hy hny).rhoU) (T.includeCompact H) =
      V.fineParameter (C.onGrading w hw hn I hc) h23 (V.includeCompact H) := by
  intro V T W H
  have h := (T.selected_parameter_shift (C.onGrading y hy hny I ht) h23).trans
    ((C.fineParameter_onGrading I h23 y hy hny ht).trans
      (C.fineParameter_onGrading I h23 w hw hn hc).symm)
  exact LinearMap.congr_fun h (C.includeCompact H)

end ClassicalFPP.BottomLayerCartan
