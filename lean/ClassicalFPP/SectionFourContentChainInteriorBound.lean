import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourContentChainExteriorBound
import ClassicalFPP.SectionFourContentChainMargins

/-! The interior chain assertion reduced to the two smallest original contents. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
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

/-- Actual interior witnesses at original content greater than one
are ambient-dominant in both directions. Consequently, once the small
original contents avoid the gap, every centre of the actual chain avoids it.
The assertion about small contents is an intermediate numerical assertion;
no absence of witnesses is assumed. -/
theorem contentChain_no_interior_centres_of_small_content_exclusion
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X,
      v ≠ 0 → 0 < (H.toForm v v).re)
    (hI : I.weight = originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))
    (Λ : nativeFullDual (n + 1))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ((Q).C.centralCharacter Λ))
    (hΛ : ∀ i, ((b).repr Λ i).im = 0)
    (S : Factors) (U : UnitarySignatureContext (P₁) p q) (hγ : U.conjugation = Γ₁)
    (hstandard : (contentLocalNativeUnitaryMatrixCoordinates c a ha U hγ).IsStandard)
    (hrev : U.ParallelogramReversalStatement) (hinterior : U.InteriorBoundaryStatement)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight) (e : U.representation d ≅ S.Y)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hgap : ∀ i, |((b).repr Λ i).re| ≤ ℓ ∨ h ≤ |((b).repr Λ i).re|)
    (hsmall : ∀ x : Fin (n + 1), 0 < |signedContent μ x| → |signedContent μ x| ≤ 1 →
      |signedContent μ x| ≤ ℓ ∨ h ≤ |signedContent μ x|) :
    ∀ k, (d.block k).content ≤ ℓ + δ ∨ h + δ ≤ (d.block k).content := by
  have havoid := contentTransformSelectedFactor_avoidsGap (n + 1) μ hμ (F) (hm) (ho) (hs)
    a ha X I h23 Λ hχ hΛ S U hγ hstandard.2.2 d hd e hℓ hwidth hgap
  obtain ⟨scale, hscale, _, _, hnorm, hno, _⟩ :=
    contentTransformSelectedLevi_positive_no_outer_witness μ hμ (F) (hm) (ho) (hs) (C)
      X I h23 a ha H hH hpos hI S U hγ hstandard hrev d hd hlocal e
  let HY := contentTransformUnitaryForm μ hμ (F) (hm) (ho) (hs) (C) X I h23 a ha
    (S.realScale scale hscale) U hγ
  have hnd := invariantForm_pullback_pairIso_nondegenerate e HY hnorm.1
  have hp := (U.positiveOnModule_pullback_pairIso_iff e HY _).mpr hnorm.2.1
  intro k
  by_contra! hk
  have hexists : ∃ x : Fin (n + 1), |c x| = a := by
    rcases unitaryDatum_block_has_row d hd k with ⟨i, _⟩ | ⟨j, _⟩
    · exact ⟨contentLevelIndex c a i, by rw [contentLevelIndex_level c a i, abs_of_pos ha]⟩
    · exact ⟨contentNegativeLevelIndex c a j, by rw [contentNegativeLevelIndex_level c a j, abs_neg, abs_of_pos ha]⟩
  have hfund := contentChainUnitary_isFundamental μ hμ a ha d hd hlocal hexists
  obtain ⟨t, ε, i, j, _, htlo, hthi, ht, hb, _, hw⟩ :=
    hinterior d k (HY.pullback e.hom) (ℓ + δ) (h + δ) hd hfund hnd
      (hstandard.2.2 d hd).1 hp havoid hk.1 hk.2
  have htop := contentLevelBlockContent_top_eq μ hμ (F) (hm) (ho) a ha d hd hlocal i
  have hbottom := contentLevelBlockContent_bottom_eq μ hμ (F) (hm) (ho) a ha d hd hlocal j
  rw [ht] at htop
  rw [hb] at hbottom
  have hg : 0 < signedContent μ (contentLevelIndex c a i) := by linarith
  by_cases hsmallt : signedContent μ (contentLevelIndex c a i) ≤ 1
  · have hsmallgap := hsmall (contentLevelIndex c a i) (by rw [abs_of_pos hg]; exact hg)
      (by rwa [abs_of_pos hg])
    rw [abs_of_pos hg] at hsmallgap
    rcases hsmallgap with hlo | hhi <;> linarith
  · have hdom : ((contentLocalTwistedWeight c a μ).shift ε i j).IsDominantIntegral :=
      Eq.mpr (congrArg (fun ζ : UnitaryWeight p q ↦ (ζ.shift ε i j).IsDominantIntegral)
        hlocal) hw.1.choose
    cases ε with
    | plus =>
      exact hno .plus i j (unitary_plus_outer_rows_of_chain_margin μ hμ a ha i j
        (by linarith) hdom) hw
    | minus =>
      exact hno .minus i j (unitary_minus_outer_rows_of_chain_margin μ hμ a ha i j
        (lt_of_not_ge hsmallt) hdom) hw

end ClassicalFPP.SectionFour
