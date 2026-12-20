import ClassicalFPP.SectionFourContentTransformGrading
import ClassicalFPP.SectionFourExplicitLocalReversal

/-! The original signed grading after a local transformed-fibre reversal. -/

noncomputable section
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private theorem odd_monotone_positive_preimage (F : ℝ → ℝ) (hm : Monotone F)
    (ho : ∀ x, F (-x) = -F x) (x : ℝ) (hx : 0 < F x) : 0 < x := by
  have hzero : F 0 = 0 := by have h := ho 0; rw [neg_zero] at h; linarith
  by_contra! h
  have he := hm h
  rw [hzero] at he
  linarith

private theorem odd_monotone_negative_preimage (F : ℝ → ℝ) (hm : Monotone F)
    (ho : ∀ x, F (-x) = -F x) (x : ℝ) (hx : F x < 0) : x < 0 := by
  have hp := odd_monotone_positive_preimage F hm ho (-x) (by rw [ho]; linarith)
  linarith

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
local notation "c" => F ∘ signedContent μ
include hμ hmono hodd

/-- Reversal on a chosen transformed level preserves the full original
absolute shifted-site multiset and the transformed signed grading.
Individual original absolute contents may move within the chosen fibres. -/
theorem contentTransformReversedRow_sites_and_grading (a : ℝ) (ha : 0 < a)
    (d : UnitaryBlockDatum (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card)
    (k : Fin d.length) (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight) :
    let ν := contentLocalReversedRow c a d k μ
    absoluteSites ν = absoluteSites μ ∧ F ∘ signedContent ν = c := by
  intro ν
  have hc : Antitone c := fun i j hij ↦ hmono (signedContent_antitone μ hμ hij)
  have habs : absoluteSites ν = absoluteSites μ :=
    contentLocalReversedRow_absoluteSites c a d k hc ha hd hk μ hlocal
  refine ⟨habs, ?_⟩
  have he := unitaryOrientationStep_bounds (d.block k)
  have hsite (i : Fin n) : site ν i = site μ i -
      if i ∈ contentLocalReversalAxes c a d k then unitaryOrientationStep (d.block k) else 0 := by
    simp only [ν, site, contentLocalReversedRow]
    ring
  have hFa (j : Fin n) (hj : c j = a ∨ c j = -a) : F |signedContent μ j| = a := by
    rcases hj with hp | hn
    · change F (signedContent μ j) = a at hp
      have hx : 0 < signedContent μ j :=
        odd_monotone_positive_preimage F hmono hodd _ (hp.symm ▸ ha)
      exact (congrArg F (abs_of_pos hx)).trans hp
    · change F (signedContent μ j) = -a at hn
      have hx : signedContent μ j < 0 :=
        odd_monotone_negative_preimage F hmono hodd _ (hn.symm ▸ neg_neg_of_pos ha)
      exact (congrArg F (abs_of_neg hx)).trans
        ((hodd _).trans (by change -F (signedContent μ j) = a; change F (signedContent μ j) = -a at hn; linarith))
  have hFν (i : Fin n) (hi : c i = a ∨ c i = -a) : F |signedContent ν i| = a := by
    obtain ⟨j, hj, hij⟩ := contentLocalReversedRow_matching_absolute_site c a d k
      hc ha hd hk μ hlocal i hi
    have heq : |signedContent ν i| = |signedContent μ j| := by
      rw [abs_signedContent, habs, hij, ← abs_signedContent]
    exact (congrArg F heq).trans (hFa j hj)
  funext i
  change F (signedContent ν i) = c i
  by_cases hp : c i = a
  · change F (signedContent μ i) = a at hp
    have hx : 0 < signedContent μ i :=
      odd_monotone_positive_preimage F hmono hodd _ (hp.symm ▸ ha)
    have hy := site_pos_of_signedContent_pos μ i hx
    have hy' : 0 ≤ site ν i := by rw [hsite]; split_ifs <;> omega
    have hcν : 0 ≤ signedContent ν i := by
      rw [signedContent_of_nonneg ν i hy']
      exact le_max_left _ _
    exact ((congrArg F (abs_of_nonneg hcν)).symm.trans (hFν i (Or.inl hp))).trans hp.symm
  by_cases hn : c i = -a
  · change F (signedContent μ i) = -a at hn
    have hx : signedContent μ i < 0 :=
      odd_monotone_negative_preimage F hmono hodd _ (hn.symm ▸ neg_neg_of_pos ha)
    have hy := site_neg_of_signedContent_neg μ i hx
    have hy' : site ν i ≤ 0 := by rw [hsite]; split_ifs <;> omega
    have hcν : signedContent ν i ≤ 0 := by
      rw [signedContent_of_nonpos ν i hy']
      exact neg_nonpos.mpr (le_max_left _ _)
    have hf := hFν i (Or.inr hn)
    rw [abs_of_nonpos hcν, hodd] at hf
    exact (show F (signedContent ν i) = -a by linarith).trans hn.symm
  · have hrow : ν i = μ i := contentLocalReversedRow_outside_level c a d k μ i hp hn
    have hs : site ν i = site μ i := by simp only [site, hrow]
    exact congrArg F (show signedContent ν i = signedContent μ i from by
      simp only [signedContent, hs, habs])

/-- The selected positive and negative original content signs remain
strict after reversal. No exponent restriction is needed for this
numerical assertion. -/
theorem contentTransformReversedRow_level_signs (a : ℝ) (ha : 0 < a)
    (d : UnitaryBlockDatum (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card)
    (k : Fin d.length) (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight) :
    let ν := contentLocalReversedRow c a d k μ
    (∀ i, c i = a → 0 < signedContent ν i) ∧
      ∀ i, c i = -a → signedContent ν i < 0 := by
  intro ν
  have hg := (contentTransformReversedRow_sites_and_grading μ hμ F hmono hodd a ha d k hd hk hlocal).2
  constructor
  · intro i hi
    apply odd_monotone_positive_preimage F hmono hodd
    have he : F (signedContent ν i) = a := (congrFun hg i).trans hi
    exact he.symm ▸ ha
  · intro i hi
    apply odd_monotone_negative_preimage F hmono hodd
    have he : F (signedContent ν i) = -a := (congrFun hg i).trans hi
    exact he.symm ▸ neg_neg_of_pos ha

end ClassicalFPP.SectionFour
