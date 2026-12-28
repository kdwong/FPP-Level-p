import ClassicalFPP.CompactGradingCentralizer
import ClassicalFPP.ProjectedParameterParabolic
import ClassicalFPP.FiniteCoefficientAdjoint
import ClassicalFPP.SemisimpleTangentCharacters
import ClassicalFPP.RationalComoduleProduct
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u


namespace BottomLayerCartan

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀


/-- The general stabilizer of a projected parameter is connected
provided the finite-type centralizer theorem holds. -/
theorem projectedParameterCompactStabilizer_connected_of_finiteCentralizers
    (hfinite : FiniteSemisimpleCentralizerConnected.{0}) (a : C.Weight) :
    ∀ x : C.projectedParameterCompactStabilizer a, x * x = x → x = 0 ∨ x = 1 := by
  let y := C.projectedParameterCompactGrading a
  let H : 𝔤 := (C.includeCompact y).val
  have hs : (ad ℂ 𝔤 H).IsSemisimple :=
    IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra
      (H := Q.C.h) (C.includeCompact y).property
  have hk : H ∈ P.k := by
    change (C.includeCompact y).val ∈ P.k
    rw [C.include_eq]
    exact y.val.property
  exact compactGrading_connected_of_finiteCentralizers (P := P) hfinite C.ambientConnected H hk hs

end BottomLayerCartan

end ClassicalFPP
