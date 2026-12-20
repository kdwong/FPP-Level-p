import ClassicalFPP.SectionFourContentLevelDelta

/-! The full radical coefficient at one arbitrary signed grading level. -/

noncomputable section
open scoped Classical BigOperators

namespace ClassicalFPP.SectionFour

variable {n : ℕ}

private theorem sign_sub_above (a x : ℝ) :
    gradingSign (a - x) = 1 - (if x = a then 1 else 0) -
      2 * (if a < x then 1 else 0) := by
  rcases lt_trichotomy x a with h | rfl | h
  · rw [gradingSign_of_pos (sub_pos.mpr h)]
    simp [h.ne, h.not_gt]
  · simp [gradingSign]
  · rw [gradingSign_of_neg (sub_neg.mpr h)]
    simp [h, h.ne.symm]

private theorem sign_sub_below (a x : ℝ) :
    gradingSign (a - x) = -1 + (if x = a then 1 else 0) +
      2 * (if x < a then 1 else 0) := by
  rcases lt_trichotomy x a with h | rfl | h
  · rw [gradingSign_of_pos (sub_pos.mpr h)]
    simp [h, h.ne]
  · simp [gradingSign]
  · rw [gradingSign_of_neg (sub_neg.mpr h)]
    simp [h.ne.symm, h.not_gt]

theorem compactRadicalCoefficient_at_level_above (c : Fin n → ℝ) (a : ℝ)
    (i : Fin n) (hi : c i = a) :
    (∑ j, gradingSign (c i - c j)) = (n : ℤ) - (contentLevelIndexSet c a).card -
      2 * contentAboveCount c a := by
  simp_rw [hi, sign_sub_above]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [contentLevelIndexSet, contentAboveCount]

theorem compactRadicalCoefficient_at_level_below (c : Fin n → ℝ) (a : ℝ)
    (i : Fin n) (hi : c i = a) :
    (∑ j, gradingSign (c i - c j)) = -(n : ℤ) + (contentLevelIndexSet c a).card +
      2 * contentBelowCount c a := by
  simp_rw [hi, sign_sub_below]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [contentLevelIndexSet, contentBelowCount]

/-- Half the full radical coefficient on the positive chosen level. -/
theorem contentLevel_radical_half_positive (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
    (i : Fin n) (hi : c i = a) :
    (1 / 2 : ℝ) * (((∑ j, gradingSign (c i - c j)) +
      symplecticRadicalWeightCoefficient c i : ℤ) : ℝ) =
        (n : ℝ) + 1 - contentLevelDelta c a := by
  rw [compactRadicalCoefficient_at_level_above c a i hi,
    symplecticRadicalWeightCoefficient_positive_level c a ha i hi]
  simp only [contentLevelDelta]
  push_cast
  ring

/-- Half the full radical coefficient on the negative chosen level. -/
theorem contentLevel_radical_half_negative (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
    (i : Fin n) (hi : c i = -a) :
    (1 / 2 : ℝ) * (((∑ j, gradingSign (c i - c j)) +
      symplecticRadicalWeightCoefficient c i : ℤ) : ℝ) =
        -((n : ℝ) + 1 - contentLevelDelta c a) := by
  rw [compactRadicalCoefficient_at_level_below c (-a) i hi,
    symplecticRadicalWeightCoefficient_negative_level c a ha i hi]
  simp only [contentLevelDelta]
  push_cast
  ring

end ClassicalFPP.SectionFour
