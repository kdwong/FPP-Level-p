import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourContentTransformNoWitness
import ClassicalFPP.SectionFourContentTransformSelectedSpectralGap
import ClassicalFPP.SectionFourContentLevelExteriorBoundary
import ClassicalFPP.SectionFourContentChainParabolic
import ClassicalFPP.SectionFourTranslatedUnitaryChain

/-! The spectral bound for an actual chain attached to the origin,
after exclusion of interior centres. -/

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

/-- A chosen component containing an original content at most one has
its first block centre within one of the translated origin. -/
theorem contentChainUnitary_first_le_of_anchor {n : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ) (a : ℝ) (ha : 0 < a)
    (d : UnitaryBlockDatum
      (contentLevelIndexSet (contentChainGrading (signedContent μ) ∘ signedContent μ) a).card
      (contentLevelIndexSet (contentChainGrading (signedContent μ) ∘ signedContent μ) (-a)).card)
    (hd : d.IsValid)
    (hlocal : contentLocalTwistedWeight
      (contentChainGrading (signedContent μ) ∘ signedContent μ) a μ = d.lowestWeight)
    (hanchor : ∃ i : Fin n,
      |contentChainGrading (signedContent μ) (signedContent μ i)| = a ∧
      |signedContent μ i| ≤ 1) :
    ∀ k : Fin d.length, k.val = 0 → (d.block k).content ≤
      contentLevelDelta (contentChainGrading (signedContent μ) ∘ signedContent μ) a + 1 := by
  obtain ⟨i, hi, hsmall⟩ := hanchor
  have hne : signedContent μ i ≠ 0 := by
    intro he
    rw [he, contentChainGrading_zero, abs_zero] at hi
    exact ha.ne' hi.symm
  have hmem : |signedContent μ i| ∈ positiveContentValues (signedContent μ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, abs_pos.mpr hne⟩
  have hgrade : contentChainGrading (signedContent μ) |signedContent μ i| = a := by
    rw [← oddMonotone_abs _ (contentChainGrading_monotone _) (contentChainGrading_odd _)]
    exact hi
  obtain ⟨j, hj⟩ := contentChainUnitary_center_cover μ hμ a ha d hd hlocal _ hmem hgrade
  intro k hk
  have hkj : k ≤ j := by change k.val ≤ j.val; omega
  have hle := hd.2.1.monotone hkj
  linarith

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

/-- For an actual chain attached to the origin, ambient first-level
positivity and exclusion of interior centres imply the entire translated
absolute spectral bound. The actual factor gap, fundamentalness,
positive normalization and exterior witness exclusion are derived. -/
theorem contentChain_absolute_spectrum_bound_of_no_interior_centres
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X,
      v ≠ 0 → 0 < (H.toForm v v).re)
    (hI : I.weight = originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))
    (Λ : nativeFullDual (n + 1))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ((Q).C.centralCharacter Λ))
    (hΛ : ∀ i, ((b).repr Λ i).im = 0)
    (S : Factors) (U : UnitarySignatureContext (P₁) p q) (hγ : U.conjugation = Γ₁)
    (hstandard : (contentLocalNativeUnitaryMatrixCoordinates c a ha U hγ).IsStandard)
    (hrev : U.ParallelogramReversalStatement) (hexterior : U.PrescribedExteriorBoundaryStatement)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight) (e : U.representation d ≅ S.Y)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hgap : ∀ i, |((b).repr Λ i).re| ≤ ℓ ∨ h ≤ |((b).repr Λ i).re|)
    (hanchor : ∃ i : Fin (n + 1), |c i| = a ∧ |signedContent μ i| ≤ 1)
    (hcentres : ∀ k, (d.block k).content ≤ ℓ + δ ∨ h + δ ≤ (d.block k).content) :
    ∀ x ∈ d.spectrum, |x - δ| ≤ ℓ := by
  have hfund := contentChainUnitary_isFundamental μ hμ a ha d hd hlocal
    (hanchor.imp fun _ hi ↦ hi.1)
  have hfirst := contentChainUnitary_first_le_of_anchor μ hμ a ha d hd hlocal hanchor
  have hle := unitary_translated_zero_chain_centres_le d hfund hℓ hwidth hfirst hcentres
  have havoid := contentTransformSelectedFactor_avoidsGap (n + 1) μ hμ (F) (hm) (ho) (hs)
    a ha X I h23 Λ hχ hΛ S U hγ hstandard.2.2 d hd e hℓ hwidth hgap
  obtain ⟨scale, hscale, _, _, hnorm, hno, _⟩ :=
    contentTransformSelectedLevi_positive_no_outer_witness μ hμ (F) (hm) (ho) (hs) (C)
      X I h23 a ha H hH hpos hI S U hγ hstandard hrev d hd hlocal e
  let HY := contentTransformUnitaryForm μ hμ (F) (hm) (ho) (hs) (C) X I h23 a ha
    (S.realScale scale hscale) U hγ
  have hnd := invariantForm_pullback_pairIso_nondegenerate e HY hnorm.1
  have hlowest := (hstandard.2.2 d hd).1
  have hp := (U.positiveOnModule_pullback_pairIso_iff e HY _).mpr hnorm.2.1
  have hnoreach := contentChain_no_reaching_of_prescribed_exterior μ hμ a ha d hd hlocal U
    hexterior (HY.pullback e.hom) hnd hlowest hp havoid hle hno
  have hcontents (k : Fin d.length) : δ ≤ (d.block k).content := by
    have hmem := (contentChainUnitary_center_mem μ hμ a ha d hd hlocal k).1
    have hpositive := (Finset.mem_filter.mp hmem).2
    linarith
  exact unitary_translated_spectrum_bound_of_no_reaches d hd hcontents hle havoid.2 hnoreach

end ClassicalFPP.SectionFour
