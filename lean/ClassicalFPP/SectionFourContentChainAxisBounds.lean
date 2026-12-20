import ClassicalFPP.SectionFourChainCoordinateBounds

/-! Coverage of the original signed axes by the actual ordered chain spectrum. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private theorem chainFactor_axis_sign {n : ℕ} (raw : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
    (u : Fin ((contentLevelIndexSet (contentChainGrading raw ∘ raw) a).card +
      (contentLevelIndexSet (contentChainGrading raw ∘ raw) (-a)).card)) :
    compactFactorSigns (contentLevelIndexSet (contentChainGrading raw ∘ raw) a).card
      (contentLevelIndexSet (contentChainGrading raw ∘ raw) (-a)).card u =
      (gradingSign (raw ((contentLocalProductAxes (contentChainGrading raw ∘ raw) a ha).symm
        (.inl u))) : ℝ) := by
  let s := contentChainGrading raw ∘ raw
  obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective u
  cases z with
  | inl i =>
    rw [contentLocalProductAxes_top]
    have hp := (contentChainGrading_pos_iff raw (contentLevelIndex s a i)).mp
      (lt_of_lt_of_eq ha (contentLevelIndex_level s a i).symm)
    simp only [compactFactorSigns, compactFactorSignedLevel, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inl]
    change (1 : ℝ) = (gradingSign (raw (contentLevelIndex s a i)) : ℝ)
    rw [gradingSign_of_pos hp]
    norm_num
  | inr i =>
    rw [contentLocalProductAxes_bottom]
    have hn := contentChainGrading_neg_of_neg raw (contentNegativeLevelIndex s a i)
      (lt_of_eq_of_lt (contentNegativeLevelIndex_level s a i) (neg_neg_of_pos ha))
    simp only [compactFactorSigns, compactFactorSignedLevel, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inr]
    change (-1 : ℝ) = (gradingSign (raw (contentNegativeLevelIndex s a i)) : ℝ)
    rw [gradingSign_of_neg hn]
    norm_num

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (a : ℝ) (ha : 0 < a)
local notation "c" => contentChainGrading (signedContent μ) ∘ signedContent μ
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => p + q
local notation "axes" => contentLocalProductAxes c a ha
local notation "δ" => contentLevelDelta c a

include hμ in
/-- Every original axis of a chosen chain is covered, with its actual
content sign, by any permutation of the chain's native matrix spectrum. -/
theorem contentChain_signed_row_threshold_on_fibre
    (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight)
    (row : Fin m → ℝ) (hrow : (List.ofFn row).Perm d.signedCoordinateList)
    (σ : Equiv.Perm (Fin m)) (param : Fin n → ℂ)
    (hparam : ∀ j, (compactFactorSigns p q (σ j) : ℂ) *
      param ((axes).symm (.inl (σ j))) = ((row j - δ : ℝ) : ℂ))
    {ℓ h : ℝ} (hlh : ℓ < h)
    (hsep : (∀ x ∈ d.spectrum, h ≤ x - δ) ∨ ∀ x ∈ d.spectrum, |x - δ| ≤ ℓ) :
    ∀ i, |c i| = a →
      (h ≤ |signedContent μ i| → h ≤ (gradingSign (signedContent μ i) : ℝ) * (param i).re) ∧
      (|signedContent μ i| < h → |(param i).re| ≤ ℓ) := by
  let index : Fin m → Fin n := fun j ↦ (axes).symm (.inl (σ j))
  let sign : Fin m → ℝ := fun j ↦ compactFactorSigns p q (σ j)
  have hindex (j : Fin m) : |c (index j)| = a := by
    change |c ((axes).symm (.inl (σ j)))| = a
    rw [contentLocalProductAxes_inl]
    exact (contentLocalFactorAxes c a ha (σ j)).property
  have hb := contentChain_signed_row_threshold_bound μ hμ a ha d hd rfl rfl
    (heq_of_eq hlocal) row hrow index sign (fun j ↦ compactFactorSigns_square p q (σ j))
    hindex param hparam hlh hsep
  intro i hi
  let u := (contentLocalFactorAxes c a ha).symm ⟨i, hi⟩
  let j := σ.symm u
  have hij : index j = i := by
    change (axes).symm (.inl (σ (σ.symm u))) = i
    rw [σ.apply_symm_apply, contentLocalProductAxes_inl]
    exact congrArg Subtype.val ((contentLocalFactorAxes c a ha).apply_symm_apply ⟨i, hi⟩)
  have hsign : sign j = (gradingSign (signedContent μ i) : ℝ) := by
    exact (chainFactor_axis_sign (signedContent μ) a ha (σ j)).trans
      (congrArg (fun k : Fin n ↦ (gradingSign (signedContent μ k) : ℝ)) hij)
  have hbi := hb j
  rwa [hij, hsign] at hbi

end ClassicalFPP.SectionFour
