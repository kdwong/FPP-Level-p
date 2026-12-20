import ClassicalFPP.SectionFourCentralOrdinaryInnerSplitData
import ClassicalFPP.OrdinaryCohomologicalComparison

/-! The actual two orders of ordinary and compact-Cartan induction for
the prescribed central theta-stable parabolic. -/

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

/-- The two actual normalized ordinary inductions use the same split
Cartan, and the intermediate cohomological induction uses the genuine
compact-Cartan parabolic in the ordinary Levi. -/
def centralOriginalCommonComparisonData :
    OrdinaryInduction.ComparisonData
      (originalContentParabolic n μ hμ
        (central_signedContent_ne_zero s hpos μ hlen hform))
      (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform)
      (centralOriginalCommonCartanPair s hs μ hlen hform)
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitSpace where
  inner := centralOriginalCommonInnerNormalizedData s hs hpos μ hμ hlen hform
  innerSplit := centralOriginalCommonInnerSplitData s hs hpos μ hμ hlen hform
  cartan := centralOriginalCommonCartanRelativeData s hs hpos μ hμ hlen hform
  outer := centralOriginalOrdinaryNormalizedData_actual s hs hpos μ hμ hlen hform
  outerSplit := centralOriginalOrdinarySplitData_actual s hs hpos μ hμ hlen hform
  leviBracket := centralOriginalOrdinaryLevi_preservesBracket s hs hpos μ hμ hlen hform

end ClassicalFPP.SectionFour
