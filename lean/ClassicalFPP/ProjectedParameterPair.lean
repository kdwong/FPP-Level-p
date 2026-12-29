import SharedGK.RationalRepresentations.SmallPresentation
import ClassicalFPP.ProjectedParameterParabolic
import ClassicalFPP.FiniteSemisimpleCentralizer
import ClassicalFPP.CompactGradingStabilizerPointSeparation
import ClassicalFPP.RationalCompactCompleteReducibility

noncomputable section

open LieAlgebra
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

variable (a : C.Weight) (ha : C.Dominant (fun _ ↦ True) a) (hne : a ≠ 0)

/-- The compact stabilizer of a projected parameter acts on the ambient Lie algebra.
Complete reducibility follows from the compact Cartan data for the projected parabolic. -/
instance projectedPairPresentation [P.pairCoordinates.Presentation] :
    (C.projectedParameterParabolic a ha hne).ambientPair.Presentation := by
  have hc := C.projectedParameterCompactStabilizer_connected a
  have hp := C.projectedParameterCompactStabilizer_pointsSeparate_of_connected a hc
  exact ABPTV.leviGroupPresentation (C.projectedParameterParabolic a ha hne)
    (C.projectedParameterBottomLayerCartan a ha hne hp hc).levi_isLinearlyReductive

end ClassicalFPP.BottomLayerCartan
