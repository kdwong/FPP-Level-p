import ClassicalFPP.SectionFourLocalReversalSites

/-! Changes of compact and noncompact root sums under a monotone
coarsening. Only roots which vanish in the coarser grading contribute. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionFour.LevelRefinement

private theorem sign_sub {f : ℝ → ℝ} (hm : Monotone f) (x y : ℝ) :
    gradingSign (x - y) - gradingSign (f x - f y) =
      if f y = f x then gradingSign (x-y) else 0 := by
  rcases lt_trichotomy (f y) (f x) with h|h|h
  · have he : y < x := lt_of_not_ge fun h' ↦ h.not_ge (hm h')
    rw [if_neg h.ne,gradingSign_of_pos (sub_pos.mpr h),gradingSign_of_pos (sub_pos.mpr he),
      sub_self]
  · rw [if_pos h,h,sub_self]
    simp [gradingSign]
  have he : x < y := lt_of_not_ge fun h' ↦ h.not_ge (hm h')
  rw [if_neg h.ne',gradingSign_of_neg (sub_neg.mpr h),gradingSign_of_neg (sub_neg.mpr he),
    sub_self]

variable {n : ℕ} (s t : Fin n → ℝ)
    (f : ℝ → ℝ) (hm : Monotone f) (ho : ∀ x, f (-x) = -f x)
    (he : ∀ i, f (t i) = s i)

def compactSum (u : Fin n → ℝ) (i : Fin n) : ℤ := ∑ j, gradingSign (u i - u j)

include f hm he in
theorem compact_change (i : Fin n) :
    compactSum t i - compactSum s i =
      ∑ j ∈ contentLevelIndexSet s (s i), gradingSign (t i - t j) := by
  unfold compactSum contentLevelIndexSet
  rw [← Finset.sum_sub_distrib,Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [he] using sign_sub hm (t i) (t j)

include f hm ho he in
theorem sign_same (i : Fin n) (hi : s i ≠ 0) : gradingSign (t i) = gradingSign (s i) := by
  have h₀ : f 0 = 0 := by have h := ho 0; rw [neg_zero] at h; linarith
  have hh := sign_sub hm (t i) 0
  rw [he,h₀,if_neg hi.symm,sub_zero,sub_zero] at hh
  exact sub_eq_zero.mp hh

include f hm ho he in
theorem noncompact_change (i : Fin n) (hi : s i ≠ 0) :
    symplecticRadicalWeightCoefficient t i - symplecticRadicalWeightCoefficient s i =
      ∑ j ∈ contentLevelIndexSet s (-s i), gradingSign (t i + t j) := by
  unfold symplecticRadicalWeightCoefficient contentLevelIndexSet
  rw [sign_same s t f hm ho he i hi,add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib,Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [sub_neg_eq_add,ho,he,neg_eq_iff_eq_neg] using sign_sub hm (t i) (-t j)

open private contentLevelIndex_map contentNegativeLevelIndex_map from
  ClassicalFPP.SectionFourLocalReversalSites

theorem sum_top (a : ℝ) (w : Fin n → ℤ) :
    ((∑ j ∈ contentLevelIndexSet s a, w j : ℤ) : ℝ) =
      ∑ j, (w (contentLevelIndex s a j) : ℝ) := by
  rw [Int.cast_sum]
  exact (congrArg Multiset.sum (contentLevelIndex_map s a (fun j ↦ (w j : ℝ)))).symm

theorem sum_bottom (a : ℝ) (w : Fin n → ℤ) :
    ((∑ j ∈ contentLevelIndexSet s (-a), w j : ℤ) : ℝ) =
      ∑ j, (w (contentNegativeLevelIndex s a j) : ℝ) := by
  rw [Int.cast_sum]
  exact (congrArg Multiset.sum (contentNegativeLevelIndex_map s a (fun j ↦ (w j : ℝ)))).symm

end ClassicalFPP.SectionFour.LevelRefinement
