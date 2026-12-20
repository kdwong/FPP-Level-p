import ClassicalFPP.SectionFourCentralPartition
import ClassicalFPP.SectionFourLocalShiftedSites

/-! The noncompact radical shift on each mirrored pair in the central datum. -/

noncomputable section
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

variable {n s j b : ℕ} (μ : Fin n → ℤ)
  (hlen : 2 * s + j + b = n)
  (hform : ∀ i, μ i =
    if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

include hlen hform

private theorem central_content_below_negative_half_zero :
    contentBelowCount (signedContent μ) (-(1 / 2 : ℝ)) = 0 := by
  unfold contentBelowCount
  apply Finset.card_eq_zero.mpr
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [central_normal_signedContent μ hlen hform]
  split_ifs <;> norm_num

private theorem central_content_above_positive_half_zero :
    contentAboveCount (signedContent μ) (1 / 2 : ℝ) = 0 := by
  unfold contentAboveCount
  apply Finset.card_eq_zero.mpr
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [central_normal_signedContent μ hlen hform]
  split_ifs <;> norm_num

/-- At each mirrored pair, the noncompact radical determinant has opposite
coefficients. Their magnitudes are exactly `n-s+1`, including the doubled
symplectic root. -/
theorem central_normal_paired_radical_coefficients
    (i : Fin n) (hi : i.val < s) :
    symplecticRadicalWeightCoefficient (signedContent μ) i =
      1 + (n : ℤ) - s ∧
    symplecticRadicalWeightCoefficient (signedContent μ) i.rev =
      -1 + (s : ℤ) - n := by
  have hci : signedContent μ i = 1 / 2 := by
    rw [central_normal_signedContent μ hlen hform, if_pos hi]
  have hcr : signedContent μ i.rev = -(1 / 2 : ℝ) := by
    rw [central_normal_signedContent μ hlen hform]
    have hr : n - s ≤ i.rev.val := by simp only [Fin.val_rev]; omega
    rw [if_neg (by omega), if_neg (by omega)]
    norm_num
  have hc := central_normal_content_counts μ hlen hform
  have hneg : (contentLevelIndexSet (signedContent μ) (-(1 / 2 : ℝ))).card = s := by
    convert hc.2.1 using 1 <;> norm_num [contentLevelIndexSet]
  have hpos : (contentLevelIndexSet (signedContent μ) (1 / 2 : ℝ)).card = s := by
    simpa only [contentLevelIndexSet] using hc.1
  have hb := central_content_below_negative_half_zero μ hlen hform
  have ha := central_content_above_positive_half_zero μ hlen hform
  constructor
  · rw [symplecticRadicalWeightCoefficient_positive_level (signedContent μ)
      (1 / 2) (by norm_num) i hci, hneg, hb]
    omega
  · rw [symplecticRadicalWeightCoefficient_negative_level (signedContent μ)
      (1 / 2) (by norm_num) i.rev hcr, hpos, ha]
    omega

end ClassicalFPP.SectionFour
