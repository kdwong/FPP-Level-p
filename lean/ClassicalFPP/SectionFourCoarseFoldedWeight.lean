import ClassicalFPP.SectionFourLocalReversalSites

/-! Radical determinant coefficients and folded compact rows for a
grading whose only values are −1, 0, and 1. -/

noncomputable section
open scoped Classical BigOperators

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : Fin n → ℝ)
  (hs : ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1)

include hs

/-- No axis lies strictly above the positive coarse level. -/
theorem coarse_contentAboveCount_one : contentAboveCount s 1 = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  rcases hs i with he | he | he <;> rw [he] at h <;> linarith

/-- No axis lies strictly below the negative coarse level. -/
theorem coarse_contentBelowCount_neg_one : contentBelowCount s (-1) = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  rcases hs i with he | he | he <;> rw [he] at h <;> linarith

/-- The radical coefficient on a positive coarse axis. -/
theorem coarse_radical_coefficient_positive (i : Fin n) (hi : s i = 1) :
    symplecticRadicalWeightCoefficient s i =
      (n : ℤ) - (contentLevelIndexSet s (-1)).card + 1 := by
  rw [symplecticRadicalWeightCoefficient_positive_level s 1 zero_lt_one i hi,
    coarse_contentBelowCount_neg_one s hs]
  ring

/-- The radical coefficient on a negative coarse axis. -/
theorem coarse_radical_coefficient_negative (i : Fin n) (hi : s i = -1) :
    symplecticRadicalWeightCoefficient s i =
      -((n : ℤ) - (contentLevelIndexSet s 1).card + 1) := by
  rw [symplecticRadicalWeightCoefficient_negative_level s 1 zero_lt_one i hi,
    coarse_contentAboveCount_one s hs]
  ring

/-- The radical coefficient on a zero coarse axis is the number of
positive axes minus the number of negative axes. -/
theorem coarse_radical_coefficient_zero (i : Fin n) (hi : s i = 0) :
    symplecticRadicalWeightCoefficient s i =
      ((contentLevelIndexSet s 1).card : ℤ) - (contentLevelIndexSet s (-1)).card := by
  have he (j : Fin n) : gradingSign (s j) =
      (if s j = 1 then (1 : ℤ) else 0) - (if s j = -1 then 1 else 0) := by
    rcases hs j with hj | hj | hj <;> rw [hj] <;> norm_num [gradingSign]
  simp only [symplecticRadicalWeightCoefficient, hi, zero_add, he]
  norm_num only [gradingSign, lt_self_iff_false, if_false, add_zero]
  rw [Finset.sum_sub_distrib]
  simp only [contentLevelIndexSet, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]

/-- The positive native folded row is translated by the number of
negative coarse axes. -/
theorem coarse_contentLocalTwistedWeight_top (μ : Fin n → ℤ)
    (t : Fin (contentLevelIndexSet s 1).card) :
    (contentLocalTwistedWeight s 1 μ).top t =
      (μ (contentLevelIndex s 1 t) : ℝ) + (contentLevelIndexSet s (-1)).card := by
  have hc := coarse_radical_coefficient_positive s hs _ (contentLevelIndex_level s 1 t)
  change ((μ (contentLevelIndex s 1 t) + (n : ℤ) + 1 -
    symplecticRadicalWeightCoefficient s (contentLevelIndex s 1 t) : ℤ) : ℝ) = _
  rw [hc]
  push_cast
  ring

/-- The negative native folded row is the negative original row,
translated by the number of positive coarse axes. -/
theorem coarse_contentLocalTwistedWeight_bottom (μ : Fin n → ℤ)
    (t : Fin (contentLevelIndexSet s (-1)).card) :
    (contentLocalTwistedWeight s 1 μ).bottom t =
      -(μ (contentNegativeLevelIndex s 1 t) : ℝ) + (contentLevelIndexSet s 1).card := by
  have hc := coarse_radical_coefficient_negative s hs _ (contentNegativeLevelIndex_level s 1 t)
  change ((-μ (contentNegativeLevelIndex s 1 t) + (n : ℤ) + 1 +
    symplecticRadicalWeightCoefficient s (contentNegativeLevelIndex s 1 t) : ℤ) : ℝ) = _
  rw [hc]
  push_cast
  ring

/-- The common shifted-site offset is the negative number of zero
coarse axes, expressed through the two nonzero level cardinalities. -/
theorem coarse_contentLocalSiteOffset :
    contentLocalSiteOffset s 1 =
      ((contentLevelIndexSet s 1).card : ℤ) + (contentLevelIndexSet s (-1)).card - n := by
  rw [contentLocalSiteOffset, coarse_contentAboveCount_one s hs,
    coarse_contentBelowCount_neg_one s hs]
  ring

end ClassicalFPP.SectionFour
