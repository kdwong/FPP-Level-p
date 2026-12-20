import ClassicalFPP.SectionFourCentralSelectedPairedWeight
import ClassicalFPP.SectionFourContentLevelRhoCoefficient

/-! The nilradical half-sum on each paired compact direction. -/

noncomputable section
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

variable {n s j b : ℕ} (μ : Fin n → ℤ)
  (hlen : 2 * s + j + b = n)
  (hform : ∀ i, μ i =
    if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

include hlen hform

private theorem central_content_above_half_zero :
    contentAboveCount (signedContent μ) (1 / 2 : ℝ) = 0 := by
  unfold contentAboveCount
  apply Finset.card_eq_zero.mpr
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [central_normal_signedContent μ hlen hform]
  split_ifs <;> norm_num

private theorem central_content_below_half_zero :
    contentBelowCount (signedContent μ) (-(1 / 2 : ℝ)) = 0 := by
  unfold contentBelowCount
  apply Finset.card_eq_zero.mpr
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [central_normal_signedContent μ hlen hform]
  split_ifs <;> norm_num

/-- The unique nonzero content level has local half-sum shift `s+1/2`. -/
theorem central_normal_contentLevelDelta :
    contentLevelDelta (signedContent μ) (1 / 2) = (s : ℝ) + 1 / 2 := by
  have hc := central_normal_content_counts μ hlen hform
  have hpos : (contentLevelIndexSet (signedContent μ) (1 / 2 : ℝ)).card = s := by
    simpa only [contentLevelIndexSet] using hc.1
  have hneg : (contentLevelIndexSet (signedContent μ) (-(1 / 2 : ℝ))).card = s := by
    convert hc.2.1 using 1 <;> norm_num [contentLevelIndexSet]
  rw [contentLevelDelta, hpos, hneg,
    central_content_above_half_zero μ hlen hform,
    central_content_below_half_zero μ hlen hform]
  push_cast
  ring

/-- The full original nilradical half-sum has opposite compact coefficients
on the two members of each mirrored pair. -/
theorem central_normal_paired_rho_coefficients (i : Fin n) (hi : i.val < s) :
    (1 / 2 : ℝ) * (((∑ k, gradingSign (signedContent μ i - signedContent μ k)) +
      symplecticRadicalWeightCoefficient (signedContent μ) i : ℤ) : ℝ) =
        (n : ℝ) - s + 1 / 2 ∧
    (1 / 2 : ℝ) * (((∑ k, gradingSign (signedContent μ i.rev - signedContent μ k)) +
      symplecticRadicalWeightCoefficient (signedContent μ) i.rev : ℤ) : ℝ) =
        -((n : ℝ) - s + 1 / 2) := by
  have hci : signedContent μ i = 1 / 2 := by
    rw [central_normal_signedContent μ hlen hform, if_pos hi]
  have hcr : signedContent μ i.rev = -(1 / 2 : ℝ) := by
    rw [central_normal_signedContent μ hlen hform]
    have hr : n - s ≤ i.rev.val := by simp only [Fin.val_rev]; omega
    rw [if_neg (by omega), if_neg (by omega)]
    norm_num
  have hd := central_normal_contentLevelDelta μ hlen hform
  constructor
  · rw [contentLevel_radical_half_positive (signedContent μ) (1 / 2)
      (by norm_num) i hci, hd]
    ring
  · rw [contentLevel_radical_half_negative (signedContent μ) (1 / 2)
      (by norm_num) i.rev hcr, hd]
    ring

end ClassicalFPP.SectionFour
