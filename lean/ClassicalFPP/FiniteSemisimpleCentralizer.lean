import ClassicalFPP.CompactGradingCentralizer
import ClassicalFPP.ProjectedStabilizerFiniteReduction
import ClassicalFPP.BlockTangentComplement
import ClassicalFPP.AffineSubgroupProductConnected

noncomputable section

open Langlands.AlgebraicGeometry TauCeti.Comodule WithConv
open scoped TensorProduct

namespace ClassicalFPP

open RationalComodule

universe u


namespace BottomLayerCartan

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P} (C : BottomLayerCartan D Q)

/-- The compact stabilizer of an actual projected parameter is connected. -/
theorem projectedParameterCompactStabilizer_connected (a : C.Weight) :
    ∀ e : C.projectedParameterCompactStabilizer a, e * e = e → e = 0 ∨ e = 1 :=
  C.projectedParameterCompactStabilizer_connected_of_finiteCentralizers
    finiteSemisimpleCentralizerConnected a

end BottomLayerCartan

end ClassicalFPP
