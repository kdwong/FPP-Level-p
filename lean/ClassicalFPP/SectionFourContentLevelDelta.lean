import ClassicalFPP.SectionFourLocalShiftedSites

noncomputable section

namespace ClassicalFPP.SectionFour

/-- The central translation for one signed pair of grading fibres,
including all exterior axes. -/
def contentLevelDelta {n : ℕ} (c : Fin n → ℝ) (a : ℝ) : ℝ :=
  ((contentLevelIndexSet c a).card + ((contentLevelIndexSet c (-a)).card : ℝ) + 1) / 2 +
    contentAboveCount c a + contentBelowCount c (-a)

theorem contentLevelDelta_eq_offset {n : ℕ} (c : Fin n → ℝ) (a : ℝ) :
    contentLevelDelta c a = ((n : ℝ) + contentLocalSiteOffset c a + 1) / 2 := by
  simp only [contentLevelDelta, contentLocalSiteOffset, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  ring

end ClassicalFPP.SectionFour
