import ClassicalFPP.NoncompactRadicalCoaction
import ClassicalFPP.RationalDeterminantTensor

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "N" => Q.compactOppositeNilradical
local notation "V" => Q.noncompactRadicalSubspace
local notation "cN" => Q.compactOppositeRadicalCoaction hC hB
local notation "cV" => Q.noncompactRadicalCoaction hC hB

/-- The determinant factors in normalized bottom-layer induction identify with the
actual noncompact radical determinant line. The scalar normalization is a choice. -/
def radicalDeterminantCancellationEquiv :
    (DeterminantLine Q.u ⊗[ℂ] DeterminantLine (N)) ≃ₗ[ℂ] DeterminantLine (V) :=
  determinantTensorLinearEquiv

set_option backward.isDefEq.respectTransparency false in
/-- The chosen determinant cancellation is an isomorphism of the actual rational
compact Levi representations, rather than an identification of dimensions alone. -/
theorem radicalDeterminantCancellationEquiv_colinear :
    Q.radicalDeterminantCancellationEquiv.toLinearMap.rTensor B ∘ₗ
        (determinantTensorCoaction Q.radicalCoaction (cN)).coact =
      (determinantLineCoaction (cV)).coact ∘ₗ Q.radicalDeterminantCancellationEquiv.toLinearMap :=
  determinantTensorLinearEquiv_colinear hB Q.radicalCoaction (cN) (cV)
    (Q.radical_det_mul_compactOpposite_det hC hB)

end ClassicalFPP.ProperThetaStableParabolic
