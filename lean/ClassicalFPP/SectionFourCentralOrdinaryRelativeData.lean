import ClassicalFPP.SectionFourCentralOrdinaryProjectionRational
import ClassicalFPP.SectionFourCentralOrdinaryPairAdjoint
import ClassicalFPP.SectionFourContentStagesRelativeData

/-! The actual relative induction datum for the central ordinary parabolic. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance : IsKilling ℂ g :=
  isKilling_complexification

/-- The original ordinary root parabolic with its full compact stabilizer,
actual Levi projection, and adjoint positive nilradical. -/
def centralOriginalOrdinaryRelativeData :
    RelativeNormalizedInductionData
      (originalSymplecticCartanPair n).pairCoordinates
      (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform) :=
  relativeDataOfProjection
    (originalSymplecticCartanPair n).pairCoordinates
    (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinaryAmbientPair s hs)
    (centralOriginalOrdinaryCompactPairRestriction s hs)
    (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinaryParabolicPair_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinaryParabolicPair_adjoint s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinaryLeviProjection_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinaryLeviProjection_adjoint s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinaryAmbient_preservesBracket s hs)
    (centralOriginalOrdinaryParabolic_preservesBracket s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinaryParabolic_adjoint_differential s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinaryLevi_preservesBracket s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinaryLevi_adjoint_differential s hs hpos μ hμ hlen hform)

end ClassicalFPP.SectionFour
