import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRelativeCorrespondent

/-! The relative correspondence with its ordinary parameter fixed. -/
set_option Elab.async false
set_option quotPrecheck false
noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 410000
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


attribute [local irreducible] SectionFour.RelativeNormalizedInductionData.rightInductionFunctor

theorem selected_relative : C.IsRelativeCorrespondent I h23 := by
  unfold IsRelativeCorrespondent
  exact C.relative_correspondent I h23

#print axioms selected_relative
end ClassicalFPP.BottomLayerCartan
