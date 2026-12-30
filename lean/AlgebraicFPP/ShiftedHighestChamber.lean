import AlgebraicFPP.GradedCartan
import ClassicalFPP.LowestTypePositiveSystem
import ClassicalFPP.CompactReferenceForms

/-! A full positive system compatible with the fixed compact positives
and the shifted highest weight of a specified compact type. -/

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


/-- One can adapt the positive roots to a single compact highest
weight without changing either the compact group or its Cartan. -/
theorem exists_dominant_shift {μ : CompactType A₀} {ξ : C.Weight}
    (hμ : D.IsHighestWeight μ ξ) (hr : C.IsRealWeight ξ) :
    ∃ (B' : Type) (_ : CommRing B') (_ : HopfAlgebra ℂ B')
      (Q' : ProperThetaStableParabolic P B') (_ : Q'.ambientPair.Presentation)
      (C' : BottomLayerCartan D Q'),
      C'.Dominant (fun _ ↦ True) (ξ + (2 : ℂ) • D.rho) := by
  have hx : C.IsRealWeight (ξ + 2 • D.rho) :=
    C.realWeightSpace.add_mem hr (C.realWeightSpace.nsmul_mem C.isRealWeight_compactRho 2)
  have htwo : (2 : ℂ) • D.rho = (2 : ℕ) • D.rho := by simp only [two_smul]
  rw [htwo]
  by_cases hne : ξ + (2 : ℕ) • D.rho = 0
  · exact ⟨B,_,_,Q,inferInstance,C,hx,fun α _ _ ↦ by rw [hne]; simp⟩
  obtain ⟨K,hK,hpos,hdom⟩ := C.exists_positiveElement_for_shiftedCompactHighest μ ξ hμ hx
  let a := ξ + (2 : ℕ) • D.rho
  let Q' := C.projectedParameterParabolicAtPositiveElement (C.includeCompact K) hK a hdom hne
  have hc := C.projectedParameterCompactStabilizer_connected a
  let C' := C.projectedParameterBottomLayerCartanAtPositiveElement (C.includeCompact K)
    hK K rfl hpos a hdom hne (C.projectedParameterCompactStabilizer_pointsSeparate_of_connected a hc) hc
  exact ⟨_,_,_,Q',ABPTV.leviGroupPresentation Q' C'.levi_isLinearlyReductive,C',hdom.1,fun α _ hα ↦ hdom.2 α hα⟩

end ClassicalFPP.BottomLayerCartan
