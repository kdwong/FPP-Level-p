import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralProjectedPair
import AlgebraicFPP.SelectedRealParameter
import AlgebraicFPP.Symplectic.SelectedParameter

set_option Elab.async false
/-! Reality of the selected parameter before and after the exterior shift. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true



namespace ClassicalFPP.BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)




variable {X : HC.{0} ρP.pair} {h23 : ABPTV.Theorem23Statement P}
  {μ : CompactType A₀} {w u : C.Weight} {ψ : Module.Dual ℂ Q.C.h}



variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] {L : PositiveCartan (ℂ ⊗[ℝ] g₀)}

theorem real_fine_at_input (I : ABPTV.BottomLayerInput C X)
    (h23 : ABPTV.Theorem23Statement P) (Λ : L.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
    C.fineParameter I h23 ∈ Q.C.rootSystem.rootSpan ℝ ∧
      C.fineParameter I h23 - Q.rhoU ∈ Q.C.rootSystem.rootSpan ℝ := by
  have hr := (C.selectedAtFineParameter I h23).parameter_real
    ((ABPTV.inCoordinates_simple ρP X).mpr I.irreducible) Λ hχ
  refine ⟨?_,hr⟩
  rw [← C.selected_parameter_shift I h23]
  exact (Q.C.rootSystem.rootSpan ℝ).add_mem hr Q.rhoU_mem_real

#print axioms real_fine_at_input
end ClassicalFPP.BottomLayerCartan
