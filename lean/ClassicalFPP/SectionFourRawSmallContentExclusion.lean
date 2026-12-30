import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourContentLevelUnitaryRealization
import ClassicalFPP.SectionFourRawContentParity
import ClassicalFPP.SectionFourRawParallelogramExclusion
import ClassicalFPP.SectionFourRawRectangleSignature
import ClassicalFPP.SectionFourRectangleNeighbour

/-! Small original contents avoid the ambient gap, using genuine fine factors. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private abbrev nativeFullDual (m : ℕ) := Module.Dual ℂ (originalNativeFullCartan m)
attribute [local instance] LieRing.ofAssociativeRing
private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "c" => signedContent μ
local notation "Q" => contentTransformParabolic (n + 1) μ hμ id monotone_id (fun _ ↦ rfl) hc
local notation "C" => contentTransformBottomLayerCartan (n + 1) μ hμ id monotone_id (fun _ ↦ rfl) hc

variable (X : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
  (I : ABPTV.BottomLayerInput
    (contentTransformBottomLayerCartan (n + 1) μ hμ id monotone_id (fun _ ↦ rfl) hc) X)
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))
local notation "Factors" => ContentTransformSelectedLeviFactors (n + 1) μ hμ id monotone_id
  (fun _ ↦ rfl) hc (C) X I h23
local notation "b" => originalNativeFullWeightBasis (n + 1)

/-- Positivity on the first noncompact level excludes every small original
absolute content from a spectral gap of width greater than one. The unitary
correspondences are supplied for the actual factors of one fixed fine
selected Levi; no representations are identified from their weights or spectra. -/
theorem rawSmallContent_avoids_ambient_gap
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X,
      v ≠ 0 → 0 < (H.toForm v v).re)
    (hI : I.weight = originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))
    (Λ : nativeFullDual (n + 1)) (hχ : HasInfinitesimalCharacter X.obj.lieAction ((Q).C.centralCharacter Λ))
    (hΛ : ∀ i, ((b).repr Λ i).im = 0)
    (hrealize : ∀ (a : ℝ) (ha : 0 < a), (∃ x, |c x| = a) → ∀ (S : Factors a ha),
      Nonempty (ContentLevelUnitaryRealization c a ha μ S.Y))
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hgap : ∀ i, |((b).repr Λ i).re| ≤ ℓ ∨ h ≤ |((b).repr Λ i).re|) :
    ∀ x : Fin (n + 1), 0 < |c x| → |c x| ≤ 1 → |c x| ≤ ℓ ∨ h ≤ |c x| := by
  intro x hx hsmall
  by_contra! hinterior
  obtain ⟨hl, hh⟩ := hinterior
  obtain ⟨S⟩ := contentTransformSelectedLevi_factors_exist (n + 1) μ hμ id monotone_id
    (fun _ ↦ rfl) hc (C) X I h23 |c x| hx H hH
  obtain ⟨R⟩ := hrealize |c x| hx ⟨x, rfl⟩ S
  obtain ⟨k⟩ := R.block_nonempty x rfl
  have hav := contentTransformSelectedFactor_avoidsGap (n + 1) μ hμ id monotone_id
    (fun _ ↦ rfl) hc |c x| hx X I h23 Λ hχ hΛ S R.unitary R.conjugation_eq
    R.standard.2.2 R.datum R.valid R.iso hℓ hwidth hgap
  rcases rawContentDatum_small_interior_shape μ hμ |c x| hx hsmall R.datum R.valid
      R.local_weight k hl hh hav with ⟨hhalf, hrect⟩ | ⟨_, hpara⟩
  · obtain ⟨scale, hscale, _, _, hnorm, hno, _⟩ :=
      contentTransformSelectedLevi_positive_no_outer_witness μ hμ id monotone_id (fun _ ↦ rfl) hc
        (C) X I h23 |c x| hx H hH hpos hI S R.unitary R.conjugation_eq R.standard
        R.theorem31.2.2.2 R.datum R.valid R.local_weight R.iso
    let HY := contentTransformUnitaryForm μ hμ id monotone_id (fun _ ↦ rfl) hc (C)
      X I h23 |c x| hx (S.realScale scale hscale) R.unitary R.conjugation_eq
    obtain ⟨y, hy, hsimple⟩ := rawRectangle_interior_forces_unit_simple_site μ hμ |c x| hhalf
      R.unitary R.theorem31.2.1 R.datum R.valid k hrect R.local_weight (HY.pullback R.iso.hom)
      (invariantForm_pullback_pairIso_nondegenerate R.iso HY hnorm.1)
      (R.standard.2.2 R.datum R.valid).1
      ((R.unitary.positiveOnModule_pullback_pairIso_iff R.iso HY _).mpr hnorm.2.1)
      hno hl hh hav
    have hu : (0 : ℝ) < 1 := by norm_num
    obtain ⟨S₁⟩ := contentTransformSelectedLevi_factors_exist (n + 1) μ hμ id monotone_id
      (fun _ ↦ rfl) hc (C) X I h23 1 hu H hH
    have hyabs : |c y| = 1 := by rcases hy with hy | hy <;> rw [hy] <;> norm_num
    obtain ⟨R₁⟩ := hrealize 1 hu ⟨y, hyabs⟩ S₁
    obtain ⟨k₁⟩ := R₁.block_nonempty y hyabs
    have hav₁ := contentTransformSelectedFactor_avoidsGap (n + 1) μ hμ id monotone_id
      (fun _ ↦ rfl) hc 1 hu X I h23 Λ hχ hΛ S₁ R₁.unitary R₁.conjugation_eq
      R₁.standard.2.2 R₁.datum R₁.valid R₁.iso hℓ hwidth hgap
    have hlhalf : ℓ < 1 / 2 := by rwa [hhalf] at hl
    obtain ⟨hpara₁, _, _⟩ := rawUnitContent_simple_site_parallelogram μ hμ R₁.datum R₁.valid
      k₁ R₁.local_weight y hy hsimple hℓ hlhalf hav₁
    exact rawContentSelectedFactor_parallelogram_no_interior μ hμ hc X I h23 1 hu H hH hpos hI
      Λ hχ hΛ S₁ R₁.unitary R₁.conjugation_eq R₁.standard R₁.theorem31.2.2.2 R₁.theorem32.1
      R₁.datum R₁.valid k₁ hpara₁ R₁.local_weight R₁.iso hℓ hwidth hgap
      (by linarith) (by linarith)
  · exact rawContentSelectedFactor_parallelogram_no_interior μ hμ hc X I h23 |c x| hx H hH hpos hI
      Λ hχ hΛ S R.unitary R.conjugation_eq R.standard R.theorem31.2.2.2 R.theorem32.1
      R.datum R.valid k hpara R.local_weight R.iso hℓ hwidth hgap hl hh

end ClassicalFPP.SectionFour
