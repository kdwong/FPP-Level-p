import ClassicalFPP.SectionFourCoarseFoldedWeight

noncomputable section
open scoped Classical BigOperators

namespace ClassicalFPP.SectionFour

variable {n : ℕ}

private theorem coarse_indicator_card (p : Fin n → Prop) [DecidablePred p] :
    (∑ i, if p i then (1 : ℤ) else 0) = ((Finset.univ.filter p).card : ℤ) := by
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
    apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]

/-- The full radical coefficient is the sum of its compact and
noncompact coefficients. On the coarse grading it is central. -/
theorem coarse_total_radical_coefficient (s : Fin n → ℝ)
    (hs : ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1) (i : Fin n) :
    (∑ j, gradingSign (s i - s j)) + symplecticRadicalWeightCoefficient s i =
      gradingSign (s i) * (2 * (n : ℤ) - (contentLevelIndexSet s 1).card -
        (contentLevelIndexSet s (-1)).card + 1) := by
  have hpair (j : Fin n) :
      gradingSign (s i - s j) + gradingSign (s i + s j) =
        gradingSign (s i) * (2 - (if s j = 1 then 1 else 0) -
          (if s j = -1 then 1 else 0)) := by
    rcases hs i with hi | hi | hi <;> rcases hs j with hj | hj | hj <;>
      rw [hi, hj] <;> norm_num [gradingSign]
  calc
    _ = (∑ j, (gradingSign (s i - s j) + gradingSign (s i + s j))) +
        gradingSign (s i) := by rw [Finset.sum_add_distrib, symplecticRadicalWeightCoefficient]; ring
    _ = (∑ j, gradingSign (s i) * (2 - (if s j = 1 then 1 else 0) -
        (if s j = -1 then 1 else 0))) + gradingSign (s i) := by simp only [hpair]
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [coarse_indicator_card, coarse_indicator_card]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change _ = gradingSign (s i) * (2 * (n : ℤ) -
        (Finset.univ.filter (fun j ↦ s j = 1)).card -
        (Finset.univ.filter (fun j ↦ s j = -1)).card + 1)
      ring

/-- Half the full radical coefficient is the ambient determinant
translation minus the common unitary central translation. -/
theorem coarse_radical_half_coefficient (s : Fin n → ℝ)
    (hs : ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1) (i : Fin n) :
    (1 / 2 : ℝ) * (((∑ j, gradingSign (s i - s j)) +
      symplecticRadicalWeightCoefficient s i : ℤ) : ℝ) =
        (gradingSign (s i) : ℝ) * ((n : ℝ) + 1 -
          (((contentLevelIndexSet s 1).card : ℝ) + (contentLevelIndexSet s (-1)).card + 1) / 2) := by
  rw [coarse_total_radical_coefficient s hs i]
  push_cast
  ring

end ClassicalFPP.SectionFour
