import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourRawParallelogramSignature
import ClassicalFPP.SectionFourContentTransformSelectedSpectralGap

/-! Exclusion of an interior raw-content parallelogram in the actual selected factor. -/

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

set_option backward.isDefEq.respectTransparency false in
private theorem reversed_avoidsGap {p q : ℕ} (d : UnitaryBlockDatum p q)
    (k : Fin d.length) {ℓ h : ℝ} (hg : d.AvoidsGap ℓ h) :
    (d.reversed k).AvoidsGap ℓ h := by
  refine ⟨hg.1, fun x hx ↦ hg.2 x ?_⟩
  let R (b : UnitaryBlock) : Prop :=
    (∃ i, x = b.content + b.exponent i ∨ x = b.content - b.exponent i) ∨
      (b.topSize ≠ b.bottomSize ∧ x = b.content)
  change ∃ j, R ((d.reversed k).block j) at hx
  change ∃ j, R (d.block j)
  obtain ⟨j, hj⟩ := hx
  refine ⟨j, ?_⟩
  change R (if j = k then (d.block j).reversed else d.block j) at hj
  split_ifs at hj <;> exact hj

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
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1))) (a : ℝ) (ha : 0 < a)

local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "Axes" => contentLocalProductAxes c a ha
local notation "c₁" => c ∘ (Axes).symm ∘ Sum.inl
local notation "P₁" => originalGradedLeviPair (p + q) (c₁)
local notation "Γ₁" => originalGradedLeviPairConjugation (p + q) (c₁)
local notation "Factors" => ContentTransformSelectedLeviFactors (n + 1) μ hμ id monotone_id
  (fun _ ↦ rfl) hc (C) X I h23 a ha
local notation "b" => originalNativeFullWeightBasis (n + 1)
local notation "δ" => contentLevelDelta c a

/-- Under ambient first-level positivity, neither orientation of an
actual raw-content parallelogram can have its original centre inside
an absolute spectral gap of width greater than one. Reversal retains
the same original representation and the exact normalized factor form. -/
theorem rawContentSelectedFactor_parallelogram_no_interior
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X,
      v ≠ 0 → 0 < (H.toForm v v).re)
    (hI : I.weight = originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))
    (Λ : nativeFullDual (n + 1)) (hχ : HasInfinitesimalCharacter X.obj.lieAction ((Q).C.centralCharacter Λ))
    (hΛ : ∀ i, ((b).repr Λ i).im = 0)
    (S : Factors) (U : UnitarySignatureContext (P₁) p q) (hγ : U.conjugation = Γ₁)
    (hstandard : (contentLocalNativeUnitaryMatrixCoordinates c a ha U hγ).IsStandard)
    (hrev : U.ParallelogramReversalStatement) (h32 : U.ParallelogramInwardStatement)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid) (k : Fin d.length)
    (hk : (d.block k).IsParallelogram)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight) (e : U.representation d ≅ S.Y)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hgap : ∀ i, |((b).repr Λ i).re| ≤ ℓ ∨ h ≤ |((b).repr Λ i).re|)
    (hl : ℓ < a) (hh : a < h) : False := by
  have hav := contentTransformSelectedFactor_avoidsGap (n + 1) μ hμ id monotone_id
    (fun _ ↦ rfl) hc a ha X I h23 Λ hχ hΛ S U hγ hstandard.2.2 d hd e hℓ hwidth hgap
  obtain ⟨scale, hscale, _, _, hnorm, hno, hreverse⟩ :=
    contentTransformSelectedLevi_positive_no_outer_witness μ hμ id monotone_id (fun _ ↦ rfl) hc
      (C) X I h23 a ha H hH hpos hI S U hγ hstandard hrev d hd hlocal e
  let HY := contentTransformUnitaryForm μ hμ id monotone_id (fun _ ↦ rfl) hc (C)
    X I h23 a ha (S.realScale scale hscale) U hγ
  rcases hk with hp | hm
  · exact rawParallelogram_plus_interior_impossible μ hμ c rfl a ha U h32 d hd k hp hlocal
      (HY.pullback e.hom) (invariantForm_pullback_pairIso_nondegenerate e HY hnorm.1)
      (hstandard.2.2 d hd).1
      ((U.positiveOnModule_pullback_pairIso_iff e HY _).mpr hnorm.2.1) hno hl hh hav
  · have hcontent := rawContentDatum_content μ hμ a ha d hd hlocal k
    have hx : ∀ t, (d.block k).exponent t ≠ 0 := by
      intro t
      have he := interior_paired_exponent_gt_half hav.1
        (by linarith : ℓ + δ < (d.block k).content)
        (by linarith : (d.block k).content < h + δ)
        ((hd.1 k).2.2.2 t)
        (hav.2 _ ⟨k, Or.inl ⟨t, Or.inl rfl⟩⟩)
        (hav.2 _ ⟨k, Or.inl ⟨t, Or.inr rfl⟩⟩)
      linarith
    obtain ⟨f, hfpos, hfno⟩ := hreverse k (Or.inr hm) hx
    obtain ⟨_, _, _, _, hν⟩ := contentTransformSelectedLevi_actual_reversed_base
      (n + 1) μ hμ id monotone_id (fun _ ↦ rfl) hc (C) X I h23 a ha hI S U hγ hstandard
      hrev d k hd (Or.inr hm) hlocal e hx
    let ν := contentLocalReversedRow c a d k μ
    have hgrading := (contentTransformReversedRow_sites_and_grading μ hμ id monotone_id
      (fun _ ↦ rfl) a ha d k hd (Or.inr hm) hlocal).2
    change signedContent ν = c at hgrading
    have hd' := unitaryDatum_reversed_isValid d k hd
    have hp' : ((d.reversed k).block k).shape = .parallelogramPlus := by
      simp [UnitaryBlockDatum.reversed, UnitaryBlock.reversed, hm]
    exact rawParallelogram_plus_interior_impossible ν hν c hgrading.symm a ha U h32
      (d.reversed k) hd' k hp' (contentLocalReversedRow_twistedWeight c a d k ha μ hlocal)
      (HY.pullback f.hom) (invariantForm_pullback_pairIso_nondegenerate f HY hnorm.1)
      (hstandard.2.2 (d.reversed k) hd').1 hfpos hfno hl hh (reversed_avoidsGap d k hav)

end ClassicalFPP.SectionFour
