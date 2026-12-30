import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourContentChainExteriorBound
import ClassicalFPP.SectionFourContentChainMargins
import ClassicalFPP.SectionFourTranslatedSpectralSeparation
import ClassicalFPP.SectionFourUnitaryBlockSpectralCenters

/-! Spectral separation on an actual component not attached to zero. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
private abbrev nativeFullDual (m : ℕ) := Module.Dual ℂ (originalNativeFullCartan m)

attribute [local instance] LieRing.ofAssociativeRing
private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "F" => contentChainGrading (signedContent μ)
local notation "hm" => contentChainGrading_monotone (signedContent μ)
local notation "ho" => contentChainGrading_odd (signedContent μ)
local notation "hs" => contentChainTransform_ne_zero (signedContent μ) hc
local notation "c" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic (n + 1) μ hμ (F) (hm) (ho) (hs)
local notation "C" => contentTransformBottomLayerCartan (n + 1) μ hμ (F) (hm) (ho) (hs)

variable (X : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
  (I : ABPTV.BottomLayerInput
    (contentTransformBottomLayerCartan (n + 1) μ hμ
      (contentChainGrading (signedContent μ)) (contentChainGrading_monotone (signedContent μ))
      (contentChainGrading_odd (signedContent μ)) (contentChainTransform_ne_zero (signedContent μ) hc)) X)
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1))) (a : ℝ) (ha : 0 < a)

local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "Axes" => contentLocalProductAxes c a ha
local notation "c₁" => c ∘ (Axes).symm ∘ Sum.inl
local notation "P₁" => originalGradedLeviPair (p + q) (c₁)
local notation "Γ₁" => originalGradedLeviPairConjugation (p + q) (c₁)
local notation "Factors" => ContentTransformSelectedLeviFactors (n + 1) μ hμ (F) (hm) (ho) (hs) (C) X I h23 a ha
local notation "b" => originalNativeFullWeightBasis (n + 1)
local notation "δ" => contentLevelDelta c a

/-- If every original absolute content of a nonempty chosen component
exceeds one, ambient positivity puts its actual translated signed spectrum
entirely above the gap or entirely in the low absolute interval.
Neither absence of witnesses nor fundamentalness is an additional premise. -/
theorem contentChain_signed_spectral_separation
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X,
      v ≠ 0 → 0 < (H.toForm v v).re)
    (hI : I.weight = originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))
    (Λ : nativeFullDual (n + 1))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ((Q).C.centralCharacter Λ))
    (hΛ : ∀ i, ((b).repr Λ i).im = 0)
    (S : Factors) (U : UnitarySignatureContext (P₁) p q) (hγ : U.conjugation = Γ₁)
    (hstandard : (contentLocalNativeUnitaryMatrixCoordinates c a ha U hγ).IsStandard)
    (hrev : U.ParallelogramReversalStatement) (hfund : U.FundamentalGapStatement)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight) (e : U.representation d ≅ S.Y)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hgap : ∀ i, |((b).repr Λ i).re| ≤ ℓ ∨ h ≤ |((b).repr Λ i).re|)
    (hexists : ∃ i : Fin (n + 1), |c i| = a)
    (hfar : ∀ i : Fin (n + 1), |c i| = a → 1 < |signedContent μ i|) :
    (∀ x ∈ d.spectrum, h ≤ x - δ) ∨ ∀ x ∈ d.spectrum, |x - δ| ≤ ℓ := by
  have hchain := contentChainUnitary_isFundamental μ hμ a ha d hd hlocal hexists
  have habs := contentTransformSelectedFactor_absolute_spectral_gap (n + 1) μ hμ (F) (hm) (ho) (hs)
    a ha X I h23 Λ hχ hΛ S U hγ hstandard.2.2 d hd e hgap
  obtain ⟨scale, hscale, _, _, hnorm, houter, _⟩ :=
    contentTransformSelectedLevi_positive_no_outer_witness μ hμ (F) (hm) (ho) (hs) (C)
      X I h23 a ha H hH hpos hI S U hγ hstandard hrev d hd hlocal e
  let HY := contentTransformUnitaryForm μ hμ (F) (hm) (ho) (hs) (C) X I h23 a ha
    (S.realScale scale hscale) U hγ
  let B := HY.pullback e.hom
  have hno (ε : UnitaryDirection) (i : Fin p) (j : Fin q) : ¬U.DirectionalWitness d B ε i j := by
    intro hw
    have hdom : ((contentLocalTwistedWeight c a μ).shift ε i j).IsDominantIntegral :=
      Eq.mpr (congrArg (fun η : UnitaryWeight p q ↦ (η.shift ε i j).IsDominantIntegral)
        hlocal) hw.1.choose
    cases ε with
    | plus =>
      have hn := contentChainGrading_neg_of_neg (signedContent μ) (contentNegativeLevelIndex c a j)
        (lt_of_eq_of_lt (contentNegativeLevelIndex_level c a j) (neg_neg_of_pos ha))
      have hf := hfar (contentNegativeLevelIndex c a j)
        (by rw [contentNegativeLevelIndex_level c a j, abs_neg, abs_of_pos ha])
      rw [abs_of_neg hn] at hf
      exact houter .plus i j (unitary_plus_outer_rows_of_chain_margin μ hμ a ha i j
        (by linarith) hdom) hw
    | minus =>
      have hp := (contentChainGrading_pos_iff (signedContent μ) (contentLevelIndex c a i)).mp
        (lt_of_lt_of_eq ha (contentLevelIndex_level c a i).symm)
      have hf := hfar (contentLevelIndex c a i)
        (by rw [contentLevelIndex_level c a i, abs_of_pos ha])
      rw [abs_of_pos hp] at hf
      exact houter .minus i j (unitary_minus_outer_rows_of_chain_margin μ hμ a ha i j hf hdom) hw
  have hpositive : ∃ x ∈ d.spectrum, 0 < x - δ := by
    let k : Fin d.length := ⟨0, hchain.1⟩
    have hcpos := (Finset.mem_filter.mp
      (contentChainUnitary_center_mem μ hμ a ha d hd hlocal k).1).2
    by_contra! hn
    have hcentre := unitaryBlock_center_mem_convex d hd k (δ) (Set.Iic 0) (convex_Iic _)
      (fun x hx ↦ hn x hx)
    exact (not_le_of_gt hcpos) hcentre
  exact unitary_translated_spectral_separation U hfund d B hd hchain
    (invariantForm_pullback_pairIso_nondegenerate e HY hnorm.1) (hstandard.2.2 d hd).1
    ((U.positiveOnModule_pullback_pairIso_iff e HY _).mpr hnorm.2.1)
    hno hℓ hwidth habs hpositive

end ClassicalFPP.SectionFour
