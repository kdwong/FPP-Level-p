import ClassicalFPP.SectionFourCoarseSiteContent
import ClassicalFPP.SectionFourUnitaryBlockContent

/-! Block contents on the exact original positive and negative coarse axes. -/

noncomputable section
open scoped Classical
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

private theorem eq_of_eq_max_ne_zero {a b : ℝ} (h : a = max 0 b) (ha : a ≠ 0) : a = b := by
  by_cases hb : 0 ≤ b
  · exact h.trans (max_eq_right hb)
  · exact False.elim (ha (h.trans (max_eq_left (le_of_lt (lt_of_not_ge hb)))))

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
local notation "c" => signedContent μ
local notation "s" => signContentGrading c
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card

variable (d : UnitaryBlockDatum
    (contentLevelIndexSet (signContentGrading (signedContent μ)) 1).card
    (contentLevelIndexSet (signContentGrading (signedContent μ)) (-1)).card)
  (hd : d.IsValid)
  (hlocal : contentLocalTwistedWeight (signContentGrading (signedContent μ)) 1 μ = d.lowestWeight)
include hμ hd hlocal

/-- The positive original content is the actual unitary block content
minus the common central translation. -/
theorem coarseBlockContent_top_eq (i : Fin p) :
    (d.block (d.topBlock i)).content - coarseUnitaryDelta s =
      c (contentLevelIndex s 1 i) := by
  have h := coarseContent_top_unitarySiteContent μ hμ i
  rw [hlocal, unitaryDatum_topSite_content d hd i] at h
  have hi : c (contentLevelIndex s 1 i) ≠ 0 := by
    intro hz
    have hs := contentLevelIndex_level s 1 i
    change Real.sign (c (contentLevelIndex s 1 i)) = 1 at hs
    rw [hz, Real.sign_zero] at hs
    norm_num at hs
  exact (eq_of_eq_max_ne_zero h hi).symm

/-- The negative original content carries the contragredient sign:
the folded block content is its negative plus the common translation. -/
theorem coarseBlockContent_bottom_eq (i : Fin q) :
    (d.block (d.bottomBlock i)).content - coarseUnitaryDelta s =
      -c (contentNegativeLevelIndex s 1 i) := by
  have h := coarseContent_bottom_unitarySiteContent μ hμ i
  rw [hlocal, unitaryDatum_bottomSite_content d hd i] at h
  have hi : -c (contentNegativeLevelIndex s 1 i) ≠ 0 := by
    apply neg_ne_zero.mpr
    intro hz
    have hs := contentNegativeLevelIndex_level s 1 i
    change Real.sign (c (contentNegativeLevelIndex s 1 i)) = -1 at hs
    rw [hz, Real.sign_zero] at hs
    norm_num at hs
  exact (eq_of_eq_max_ne_zero h hi).symm

end ClassicalFPP.SectionFour
