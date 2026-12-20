import ClassicalFPP.SectionFourCoarseContentGrading
import ClassicalFPP.SectionFourExplicitLocalReversal

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
include hμ
local notation "s" => signContentGrading (signedContent μ)

/-- Reversal in the merged unitary factor preserves the original
absolute shifted sites and the coarse sign grading. The individual
nonzero absolute contents are not required to remain on the same axes. -/
theorem coarseContentReversedRow_sites_and_grading
    (d : UnitaryBlockDatum (contentLevelIndexSet s 1).card (contentLevelIndexSet s (-1)).card)
    (k : Fin d.length) (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hlocal : contentLocalTwistedWeight s 1 μ = d.lowestWeight) :
    let ν := contentLocalReversedRow s 1 d k μ
    absoluteSites ν = absoluteSites μ ∧ signContentGrading (signedContent ν) = s := by
  intro ν
  have hs : Antitone s := signContentGrading_antitone _ (signedContent_antitone μ hμ)
  have habs : absoluteSites ν = absoluteSites μ :=
    contentLocalReversedRow_absoluteSites s 1 d k hs zero_lt_one hd hk μ hlocal
  refine ⟨habs, ?_⟩
  have he := unitaryOrientationStep_bounds (d.block k)
  have hsite (i : Fin n) : site ν i = site μ i -
      if i ∈ contentLocalReversalAxes s 1 d k then unitaryOrientationStep (d.block k) else 0 := by
    simp only [ν, site, contentLocalReversedRow]
    ring
  have hnonzero (i : Fin n) (hi : s i = 1 ∨ s i = -1) : 0 < |signedContent ν i| := by
    obtain ⟨j, hj, hij⟩ := contentLocalReversedRow_matching_absolute_site s 1 d k
      hs zero_lt_one hd hk μ hlocal i hi
    have hjne : signedContent μ j ≠ 0 := by
      intro hz
      rcases hj with hj | hj <;> simp [signContentGrading, hz] at hj
    have heq : |signedContent ν i| = |signedContent μ j| := by
      rw [abs_signedContent, habs, hij, ← abs_signedContent]
    exact heq.symm ▸ abs_pos.mpr hjne
  funext i
  rcases signContentGrading_values (signedContent μ) i with hi | hi | hi
  · have hneg : signedContent μ i < 0 := signContentGrading_eq_neg_one_iff.mp hi
    have hy := site_neg_of_signedContent_neg μ i hneg
    have hy' : site ν i ≤ 0 := by rw [hsite]; split_ifs <;> omega
    have hcν : signedContent ν i ≤ 0 := by
      rw [signedContent_of_nonpos ν i hy']
      exact neg_nonpos.mpr (le_max_left _ _)
    have hab := hnonzero i (Or.inr hi)
    rw [abs_of_nonpos hcν] at hab
    exact (Real.sign_of_neg (by linarith : signedContent ν i < 0)).trans hi.symm
  · have hrow : ν i = μ i := contentLocalReversedRow_outside_level s 1 d k μ i
      (by rw [hi]; norm_num) (by rw [hi]; norm_num)
    have hsites : site ν i = site μ i := by simp only [site, hrow]
    have hcν : signedContent ν i = signedContent μ i := by
      simp only [signedContent, hsites, habs]
    exact congrArg Real.sign hcν
  · have hpos : 0 < signedContent μ i := signContentGrading_eq_one_iff.mp hi
    have hy := site_pos_of_signedContent_pos μ i hpos
    have hy' : 0 ≤ site ν i := by rw [hsite]; split_ifs <;> omega
    have hcν : 0 ≤ signedContent ν i := by
      rw [signedContent_of_nonneg ν i hy']
      exact le_max_left _ _
    have hab := hnonzero i (Or.inl hi)
    rw [abs_of_nonneg hcν] at hab
    exact (Real.sign_of_pos hab).trans hi.symm

end ClassicalFPP.SectionFour
