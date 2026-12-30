import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourRawSmallContentExclusion
import ClassicalFPP.SectionFourContentChainInteriorBound
import ClassicalFPP.SectionFourContentChainMargins

/-! The absolute spectral bound for the actual chain attached to zero. -/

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

/-- Every signed spectral coordinate of the actual component attached
to zero lies in the low absolute interval. Interior centres, forbidden
directional witnesses and ambient dominance are all derived from the
stated signature theorems and the same original positive Hermitian form.
The supplied realizations concern actual factors, with their exact
prescribed lowest types and module isomorphisms. -/
theorem contentChain_absolute_spectrum_bound
    (Iraw : ABPTV.BottomLayerInput
      (contentTransformBottomLayerCartan (n + 1) μ hμ id monotone_id (fun _ ↦ rfl) hc) X)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X,
      v ≠ 0 → 0 < (H.toForm v v).re)
    (hI : I.weight = originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))
    (hIraw : Iraw.weight = originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))
    (Λ : nativeFullDual (n + 1))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ((Q).C.centralCharacter Λ))
    (hΛ : ∀ i, ((b).repr Λ i).im = 0)
    (hrealize : ∀ (t : ℝ) (ht : 0 < t), (∃ i, |signedContent μ i| = t) → ∀
      (S₀ : ContentTransformSelectedLeviFactors (n + 1) μ hμ id monotone_id (fun _ ↦ rfl) hc
        (contentTransformBottomLayerCartan (n + 1) μ hμ id monotone_id (fun _ ↦ rfl) hc)
        X Iraw h23 t ht), Nonempty (ContentLevelUnitaryRealization (signedContent μ) t ht μ S₀.Y))
    (S : Factors) (R : ContentLevelUnitaryRealization c a ha μ S.Y)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hgap : ∀ i, |((b).repr Λ i).re| ≤ ℓ ∨ h ≤ |((b).repr Λ i).re|)
    (hanchor : ∃ i : Fin (n + 1), |c i| = a ∧ |signedContent μ i| ≤ 1) :
    ∀ x ∈ R.datum.spectrum, |x - δ| ≤ ℓ := by
  have hχraw : HasInfinitesimalCharacter X.obj.lieAction
      ((contentTransformParabolic (n + 1) μ hμ id monotone_id (fun _ ↦ rfl) hc).C.centralCharacter Λ) := hχ
  have hsmall := rawSmallContent_avoids_ambient_gap μ hμ hc X Iraw h23 H hH hpos hIraw
    Λ hχraw hΛ hrealize hℓ hwidth hgap
  have hcentres := contentChain_no_interior_centres_of_small_content_exclusion μ hμ hc X I h23 a ha
    H hH hpos hI Λ hχ hΛ S R.unitary R.conjugation_eq R.standard R.theorem31.2.2.2
    R.theorem32.2.1 R.datum R.valid R.local_weight R.iso hℓ hwidth hgap hsmall
  exact contentChain_absolute_spectrum_bound_of_no_interior_centres μ hμ hc X I h23 a ha
    H hH hpos hI Λ hχ hΛ S R.unitary R.conjugation_eq R.standard R.theorem31.2.2.2
    R.theorem32.2.2.2 R.datum R.valid R.local_weight R.iso hℓ hwidth hgap hanchor hcentres

end ClassicalFPP.SectionFour
