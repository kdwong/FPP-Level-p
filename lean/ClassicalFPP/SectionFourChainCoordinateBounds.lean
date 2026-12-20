import ClassicalFPP.SectionFourContentChainUnitaryFundamental
import ClassicalFPP.SectionFourUnitaryBlockSpectralCenters
import ClassicalFPP.SectionFourCoarseSelectedSpectralGap

/-! The threshold inequalities supplied by a separated actual content chain. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFour

/-- Signed spectral separation on a content component gives the exact
coordinate inequalities for the threshold parabolic. The centres identify
the side of the threshold; no coordinate allocation is assumed. -/
theorem contentChain_signed_row_threshold_bound
    {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (a : ℝ) (ha : 0 < a)
    {p q m : ℕ} (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hp : p = (contentLevelIndexSet (contentChainGrading (signedContent μ) ∘ signedContent μ) a).card)
    (hq : q = (contentLevelIndexSet (contentChainGrading (signedContent μ) ∘ signedContent μ) (-a)).card)
    (hlocal : HEq (contentLocalTwistedWeight
      (contentChainGrading (signedContent μ) ∘ signedContent μ) a μ) d.lowestWeight)
    (row : Fin m → ℝ) (hrow : (List.ofFn row).Perm d.signedCoordinateList)
    (index : Fin m → Fin n) (sign : Fin m → ℝ) (hsign : ∀ j, sign j * sign j = 1)
    (hindex : ∀ j, |(contentChainGrading (signedContent μ) ∘ signedContent μ) (index j)| = a)
    (param : Fin n → ℂ)
    (hparam : ∀ j, (sign j : ℂ) * param (index j) =
      ((row j - contentLevelDelta (contentChainGrading (signedContent μ) ∘ signedContent μ) a : ℝ) : ℂ))
    {ℓ h : ℝ} (hlh : ℓ < h)
    (hsep : (∀ x ∈ d.spectrum,
        h ≤ x - contentLevelDelta (contentChainGrading (signedContent μ) ∘ signedContent μ) a) ∨
      ∀ x ∈ d.spectrum,
        |x - contentLevelDelta (contentChainGrading (signedContent μ) ∘ signedContent μ) a| ≤ ℓ) :
    ∀ j,
      (h ≤ |signedContent μ (index j)| → h ≤ sign j * (param (index j)).re) ∧
      (|signedContent μ (index j)| < h → |(param (index j)).re| ≤ ℓ) := by
  subst p q
  have hlocal' := eq_of_heq hlocal
  intro j
  have hgrade : contentChainGrading (signedContent μ) |signedContent μ (index j)| = a := by
    rw [← oddMonotone_abs _ (contentChainGrading_monotone (signedContent μ))
      (contentChainGrading_odd (signedContent μ))]
    exact hindex j
  have hnonzero : signedContent μ (index j) ≠ 0 := by
    intro hz
    rw [hz, abs_zero, contentChainGrading_zero] at hgrade
    exact ha.ne' hgrade.symm
  have hmem : |signedContent μ (index j)| ∈ positiveContentValues (signedContent μ) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨index j, Finset.mem_univ _, rfl⟩,
      abs_pos.mpr hnonzero⟩
  obtain ⟨k, hk⟩ := contentChainUnitary_center_cover μ hμ a ha d hd hlocal'
    |signedContent μ (index j)| hmem hgrade
  have hx : row j ∈ d.spectrum :=
    (UnitaryBlockDatum.mem_signedCoordinateList_iff d _).mp
      (hrow.mem_iff.mp (List.mem_ofFn.mpr ⟨j, rfl⟩))
  have hr := congrArg Complex.re (hparam j)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
  rcases hsep with hhigh | hlow
  · have hc := unitaryBlock_center_high d hd _ h hhigh k
    rw [hk] at hc
    exact ⟨fun _ ↦ hr ▸ hhigh _ hx, fun hj ↦ False.elim ((not_lt_of_ge hc) hj)⟩
  · have hc := unitaryBlock_center_abs_le d hd _ ℓ hlow k
    rw [hk, abs_abs] at hc
    refine ⟨fun hj ↦ False.elim ((not_le_of_gt hlh) (hj.trans hc)), fun _ ↦ ?_⟩
    have hs : |sign j| = 1 := by
      calc
        _ = Real.sqrt (sign j * sign j) := by rw [← sq, Real.sqrt_sq_eq_abs]
        _ = 1 := by rw [hsign]; norm_num
    have hh := hlow _ hx
    rw [← hr, abs_mul, hs, one_mul] at hh
    exact hh

end ClassicalFPP.SectionFour
