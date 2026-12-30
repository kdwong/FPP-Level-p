import AlgebraicFPP.SelectedParameterChange
import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SelectedParameter

noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 465000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan
open RationalComodule Representations

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q) {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
  (h23 : ABPTV.Theorem23Statement P)

/-- Choosing the fine Cartan representative changes neither the
inducing representation nor the space of invariant forms. -/
theorem selected_fine_hermitian : (C.selectedAtFineParameter I h23).HermiticityPreserved :=
  I.selectedLevi_hermiticity h23

/-- All bottom-layer signature comparisons use the same lowest weight,
irrespective of the chosen representative of the infinitesimal character. -/
theorem selected_fine_signatures : (C.selectedAtFineParameter I h23).HasBottomLayerSignatures := by
  unfold selectedAtFineParameter
  exact signatures_at_parameter (I.selectedLevi h23) (C.fineParameter I h23 - Q.rhoU)
    (C.selected_fine_character I h23)
    (by rw [sub_add_cancel]; exact C.has_fine_character I h23)
    (I.selectedLevi_signatures h23)

end ClassicalFPP.BottomLayerCartan
