import ClassicalFPP.SectionFourCentralOrdinaryNestedAmbientPairs
import ClassicalFPP.SectionFourContentStagesRelativeData

/-! The two actual relative induction data attached to the central
ordinary and compact-Cartan nested parabolics. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "A" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "R" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)

/-- Relative ordinary induction inside the prescribed original content
Levi, with the kernel of the actual inner Levi retraction as its rational
positive radical. -/
def centralOriginalCommonInnerRelativeData :
    RelativeNormalizedInductionData (R).leviPair
      (centralOriginalCommonCartanPair s hs μ hlen hform) :=
  relativeDataOfProjection
    (R).leviPair
    (centralOriginalCommonCartanPair s hs μ hlen hform)
    (centralOriginalCommonContentLeviAmbientPair s hs hpos μ hμ hlen hform)
    (centralOriginalCommonContentLeviCompactRestriction s hs hpos μ hμ hlen hform)
    (centralOriginalInnerParabolic s hs hpos μ hμ hlen hform)
    (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform)
    (centralOriginalCommonInner_inContentLevi_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalCommonInner_inContentLevi_adjoint s hs hpos μ hμ hlen hform)
    (centralOriginalInnerLeviProjection s hs hpos μ hμ hlen hform)
    (centralOriginalCommonInnerLeviProjection_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalCommonInnerLeviProjection_adjoint s hs hpos μ hμ hlen hform)
    (centralOriginalCommonContentLevi_preservesBracket s hs hpos μ hμ hlen hform)
    (centralOriginalCommonInnerParabolic_preservesBracket s hs hpos μ hμ hlen hform)
    (centralOriginalCommonInnerParabolic_adjoint_differential s hs hpos μ hμ hlen hform)
    (centralOriginalCommonCartan_preservesBracket s hs μ hlen hform)
    (centralOriginalCommonCartan_adjoint_differential s hs μ hlen hform)

/-- Relative compact-Cartan cohomological induction inside the actual
ordinary Levi, with the kernel of the actual compact-Cartan Levi
retraction as its rational positive radical. -/
def centralOriginalCommonCartanRelativeData :
    RelativeNormalizedInductionData
      (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform)
      (centralOriginalCommonCartanPair s hs μ hlen hform) :=
  relativeDataOfProjection
    (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform)
    (centralOriginalCommonCartanPair s hs μ hlen hform)
    (centralOriginalCommonOrdinaryLeviAmbientPair s hs hpos μ hμ hlen hform)
    (centralOriginalCommonOrdinaryLeviCompactRestriction s hs hpos μ hμ hlen hform)
    (centralOriginalCartanParabolic s hs hpos μ hμ hlen hform)
    (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform)
    (centralOriginalCommonCartan_inOrdinaryLevi_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalCommonCartan_inOrdinaryLevi_adjoint s hs hpos μ hμ hlen hform)
    (centralOriginalCartanLeviProjection s hs hpos μ hμ hlen hform)
    (centralOriginalCommonCartanLeviProjection_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalCommonCartanLeviProjection_adjoint s hs hpos μ hμ hlen hform)
    (centralOriginalCommonOrdinaryLevi_preservesBracket s hs hpos μ hμ hlen hform)
    (centralOriginalCommonCartanParabolic_preservesBracket s hs hpos μ hμ hlen hform)
    (centralOriginalCommonCartanParabolic_adjoint_differential s hs hpos μ hμ hlen hform)
    (centralOriginalCommonCartan_preservesBracket s hs μ hlen hform)
    (centralOriginalCommonCartan_adjoint_differential s hs μ hlen hform)

end ClassicalFPP.SectionFour
