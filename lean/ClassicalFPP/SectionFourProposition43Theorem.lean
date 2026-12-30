import AlgebraicFPP.Symplectic.SplitSelectedRealization
import AlgebraicFPP.Symplectic.CanonicalRange
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SectionFourSymplecticTheorem23
import ClassicalFPP.SectionFourSelectedZeroPrincipalData
import ClassicalFPP.SectionFourContentChainThresholdBounds
import ClassicalFPP.SectionFourThresholdGoodRangeContradiction
import ClassicalFPP.SectionFourZeroContentHighExponent
import ClassicalFPP.SectionFourContentLevelUnitaryRealization

/-! Proposition 4.3 for the original symplectic representation and its selected residual factor. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification
private abbrev proposition43FullDual (m : ℕ) := Module.Dual ℂ (originalNativeFullCartan m)

/-- A genuine real split inducing parameter in a principal series
containing the same prescribed representation. Its line exponents are
the absolute values of the split differentials; zero differentials are allowed. -/
def HasActualZeroPrincipalExponentAtLeast
    (m : ℕ)
    (Y : HC.{0} (splitSymplecticPresentation m).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra m)) (h : ℝ) : Prop :=
  ∃ (γ : Representations.{0} (zeroSignCartanPair m)) (ν : Module.Dual ℂ (Fin m → ℂ)) (i : Fin m),
    OrdinaryInduction.IsFineAt γ 0 ∧ Module.finrank ℂ γ.V = 1 ∧
    (originalZeroFinePrincipalData m).FineOccurs γ δ ∧
    Representations.IsSubquotient (ABPTV.inCoordinates (splitSymplecticPresentation m) Y) ((originalZeroFinePrincipalData m).principal γ ν) ∧
    (∀ j, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν j).im = 0) ∧
    h ≤ |(OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re|

variable (m : ℕ) (μ : Fin m → ℤ) (hμ : Antitone μ)

  (X : HC.{0} (splitSymplecticPresentation m).pair)
  (δ : CompactType (compactSymplecticCoordinateAlgebra m)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation m) X).IsIrreducible)
  (hlow : (originalNativeCompactWeightData m).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation m) X).coaction δ)
  (hweight : (originalNativeCompactWeightData m).IsHighestWeight δ
    (originalNativeCompactWeight m (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair m))

/-- The supplied unitary interpretations concern actual selected factors,
with their prescribed lowest weights and actual representation isomorphisms.
No spectral assignment or absence of directional witnesses is a field. -/
def Proposition43UnitaryInputs (hc : signedContent μ ≠ 0) : Prop :=
  let c := signedContent μ
  let F := contentChainGrading c
  let hm := contentChainGrading_monotone c
  let ho := contentChainGrading_odd c
  let hs := contentChainTransform_ne_zero c hc
  let Craw := contentTransformBottomLayerCartan m μ hμ id monotone_id (fun _ ↦ rfl) hc
  let Cchain := contentTransformBottomLayerCartan m μ hμ F hm ho hs
  let Iraw : ABPTV.BottomLayerInput Craw X :=
    contentTransformBottomLayerInput m μ hμ id monotone_id (fun _ ↦ rfl) hc X δ hX hlow hweight
  let Ichain : ABPTV.BottomLayerInput Cchain X :=
    contentTransformBottomLayerInput m μ hμ F hm ho hs X δ hX hlow hweight
  (∀ (t : ℝ) (ht : 0 < t), (∃ i : Fin m, |c i| = t) →
    ∀ S : ContentTransformSelectedLeviFactors m μ hμ id monotone_id (fun _ ↦ rfl) hc
      Craw X Iraw h23 t ht, Nonempty (ContentLevelUnitaryRealization c t ht μ S.Y)) ∧
  (∀ (a : ℝ) (ha : 0 < a), (∃ i : Fin m, |(F ∘ c) i| = a) →
    ∀ S : ContentTransformSelectedLeviFactors m μ hμ F hm ho hs Cchain X Ichain h23 a ha,
      Nonempty (ContentLevelUnitaryRealization (F ∘ c) a ha μ S.Y))

/-- The raw and chain families are obtained from the corresponding selected
modules by induction in stages and the prescribed lowest-type criterion. -/
theorem proposition43UnitaryInputs_of_classification
    (hc : signedContent μ ≠ 0)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation m) X)
    (hH : H.Nondegenerate)
    (hU : ∀ (c : Fin m → ℝ) (a : ℝ) (ha : 0 < a),
      (∃ i, |c i| = a) → ContentLevelUnitaryTheorems c a ha)
    (Λ : proposition43FullDual m)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan m μ hμ).centralCharacter Λ))
    (hΛ : ∀ i, ((originalNativeFullWeightBasis m).repr Λ i).im = 0) :
    Proposition43UnitaryInputs m μ hμ X δ hX hlow hweight h23 hc := by
  let c := signedContent μ
  let F := contentChainGrading c
  let hm := contentChainGrading_monotone c
  let ho := contentChainGrading_odd c
  let hs := contentChainTransform_ne_zero c hc
  constructor
  · intro a ha hlevel S
    exact contentLevelUnitaryRealization_of_classification m μ hμ id monotone_id (fun _ ↦ rfl) hc
      a ha X δ hX hlow hweight h23 H hH Λ hχ hΛ S (hU c a ha hlevel)
  · intro a ha hlevel S
    exact contentLevelUnitaryRealization_of_classification m μ hμ F hm ho hs
      a ha X δ hX hlow hweight h23 H hH Λ hχ hΛ S (hU (F ∘ c) a ha hlevel)

/-- Both assertions of Proposition 4.3 when the fine content grading is
nonzero. The residual representation is chosen by an actual tensor
factorization of the original selected fine Levi module. -/
def Proposition43NonzeroConclusion (hc : signedContent μ ≠ 0) (ℓ h : ℝ) : Prop :=
  let c := signedContent μ
  let F := contentChainGrading c
  let hm := contentChainGrading_monotone c
  let ho := contentChainGrading_odd c
  let hs := contentChainTransform_ne_zero c hc
  let Cchain := contentTransformBottomLayerCartan m μ hμ F hm ho hs
  let Ichain : ABPTV.BottomLayerInput Cchain X :=
    contentTransformBottomLayerInput m μ hμ F hm ho hs X δ hX hlow hweight
  let Cfine := originalContentBottomLayerCartan m μ hμ hc
  let I₀ : ABPTV.BottomLayerInput Cfine X := originalContentBottomLayerInput m μ hμ hc X δ hX hlow hweight
  let r := (contentLevelIndexSet c 0).card
  let c₂ := c ∘ (zeroContentProductAxes c).symm ∘ Sum.inr
  (∀ (a : ℝ) (ha : 0 < a)
      (S : ContentTransformSelectedLeviFactors m μ hμ F hm ho hs Cchain X Ichain h23 a ha)
      (R : ContentLevelUnitaryRealization (F ∘ c) a ha μ S.Y),
      (∃ i : Fin m, |(F ∘ c) i| = a ∧ |c i| ≤ 1) →
        ∀ x ∈ R.datum.spectrum, |x - contentLevelDelta (F ∘ c) a| ≤ ℓ) ∧
  ∃ S : OriginalContentSelectedZeroFactors m μ hμ hc Cfine X I₀ h23,
    ∃ δ₀ : CompactType (compactSymplecticCoordinateAlgebra r),
      (originalNativeCompactWeightData r).IsLowest
        (ABPTV.inCoordinates (splitSymplecticPresentation r) (zeroGradeObject c₂ (zeroContentProductAxes_zero_grading c) S.W S.W_harishChandra)).coaction δ₀ ∧
      (originalNativeCompactWeightData r).IsHighestWeight δ₀
        (originalNativeCompactWeight r (fun j ↦ (zeroContentFibreWeight μ j : ℂ))) ∧
      HasActualZeroPrincipalExponentAtLeast r
        (zeroGradeObject c₂ (zeroContentProductAxes_zero_grading c) S.W S.W_harishChandra) δ₀ h

/-- The full conclusion includes the all-zero grading. In that case
there are no positive blocks and the original representation itself is
the residual representation. -/
def Proposition43Conclusion (ℓ h : ℝ) : Prop :=
  (signedContent μ = 0 → HasActualZeroPrincipalExponentAtLeast m X δ h) ∧
  ∀ hc : signedContent μ ≠ 0,
    Proposition43NonzeroConclusion m μ hμ X δ hX hlow hweight h23 hc ℓ h

section Nonzero
variable {n : ℕ}

/-- Proposition 4.3 for nonzero fine grading, including the derivation
of the genuine residual exponent and of every good-range inequality. -/
theorem original_proposition43_nonzero
    (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
    (X : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1))) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).IsIrreducible)
    (hlow : (originalNativeCompactWeightData (n + 1)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction δ)
    (hweight : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))
    (hIrred : ABPTV.GoodRangeSimple (P := originalSymplecticCartanPair (n + 1))
      (originalCompact_isLinearlyReductive (n + 1)))
    (h41 : ∀ r : ℕ, (originalZeroFinePrincipalData r).Proposition41cStatement)
    (hunitary : Proposition43UnitaryInputs (n + 1) μ hμ X δ hX hlow hweight h23 hc)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X,
      v ≠ 0 → 0 < (H.toForm v v).re)
    (hno : ¬ ABPTV.HasProperWeaklyGood (P := originalSymplecticCartanPair (n + 1))
      (originalCompact_isLinearlyReductive (n + 1)) X)
    (Λ : proposition43FullDual (n + 1))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan (n + 1) μ hμ).centralCharacter Λ))
    (hΛ : ∀ i, ((originalNativeFullWeightBasis (n + 1)).repr Λ i).im = 0)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hgap : ∀ i, |((originalNativeFullWeightBasis (n + 1)).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis (n + 1)).repr Λ i).re|)
    (hocc : h ∈ coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis (n + 1)) Λ) :
    Proposition43NonzeroConclusion (n + 1) μ hμ X δ hX hlow hweight h23 hc ℓ h := by
  let c := signedContent μ
  let F := contentChainGrading c
  let hm := contentChainGrading_monotone c
  let ho := contentChainGrading_odd c
  let hs := contentChainTransform_ne_zero c hc
  let Cchain := contentTransformBottomLayerCartan (n + 1) μ hμ F hm ho hs
  let Craw := contentTransformBottomLayerCartan (n + 1) μ hμ id monotone_id (fun _ ↦ rfl) hc
  let Ichain : ABPTV.BottomLayerInput Cchain X :=
    contentTransformBottomLayerInput (n + 1) μ hμ F hm ho hs X δ hX hlow hweight
  let Iraw : ABPTV.BottomLayerInput Craw X :=
    contentTransformBottomLayerInput (n + 1) μ hμ id monotone_id (fun _ ↦ rfl) hc X δ hX hlow hweight
  let Cfine := originalContentBottomLayerCartan (n + 1) μ hμ hc
  let Qfine := originalContentParabolic (n + 1) μ hμ hc
  let I₀ : ABPTV.BottomLayerInput Cfine X := originalContentBottomLayerInput (n + 1) μ hμ hc X δ hX hlow hweight
  let Zfine : ABPTV.CorrespondingLeviDatum Cfine X
      (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))
      (originalNativeCompactWeight (n + 1) (fun i ↦ (signedContent μ i : ℂ))) :=
    ABPTV.BottomLayerInput.selectedLevi (C := Cfine) (X := X) I₀ h23
  let Ψ : proposition43FullDual (n + 1) := Zfine.parameter + Qfine.rhoU
  let b := originalNativeFullWeightBasis (n + 1)
  obtain ⟨hraw, hchain⟩ := hunitary
  constructor
  · intro a ha S R hanchor
    exact contentChain_absolute_spectrum_bound μ hμ hc X Ichain h23 a ha Iraw H hH hpos rfl rfl
      Λ hχ hΛ hraw S R hℓ hwidth hgap hanchor
  · obtain ⟨S⟩ := originalContentSelectedZero_factors_exist (n + 1) μ hμ hc Cfine X I₀ h23 H hH
    obtain ⟨δ₀, hδ₀, hw₀, γ, ν, hγ, hdim, hγocc, hsel, hνreal, hspectrum⟩ :=
      originalContentSelectedZero_actual_principal_data (n + 1) μ hμ hc X δ hX hlow hweight h23
        S Λ hχ hΛ (h41 _)
    let exponent (j : Fin (contentLevelIndexSet c 0).card) :=
      |(OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν j).re|
    suffices hhigh : ∃ j, h ≤ exponent j by
      obtain ⟨j, hj⟩ := hhigh
      exact ⟨S, δ₀, hδ₀, hw₀, γ, ν, j, hγ, hdim, hγocc, hsel, hνreal, hj⟩
    by_contra! hnone
    have hbelow : ∀ x ∈ Finset.univ.val.map exponent, x < h :=
      Multiset.forall_mem_map_iff.mpr (fun j _ ↦ hnone j)
    rw [← hspectrum] at hbelow
    have hΨspectrum : coordinateAbsoluteRealSpectrum b Ψ = coordinateAbsoluteRealSpectrum b Λ :=
      (originalContent_corresponding_real_absoluteSpectrum (n + 1) μ hμ hc
        Cfine X hX I₀.weight I₀.lambdaA Zfine Λ hχ hΛ).2
    have hgapΨ : ∀ x ∈ coordinateAbsoluteRealSpectrum b Ψ, x ≤ ℓ ∨ h ≤ x := by
      rw [hΨspectrum, coordinateAbsoluteRealSpectrum]
      exact Multiset.forall_mem_map_iff.mpr (fun i _ ↦ hgap i)
    have hzero (i : Fin (n + 1)) (hi : c i = 0) : |(b.repr Ψ i).re| ≤ ℓ := by
      have hirange : i ∈ Set.range (contentLevelIndex c 0) := by
        rw [contentLevelIndex, Finset.range_orderEmbOfFin]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      obtain ⟨j, rfl⟩ := hirange
      have hmem : |(b.repr Ψ (contentLevelIndex c 0 j)).re| ∈ coordinateAbsoluteRealSpectrum b Ψ :=
        Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ _))
      exact (hgapΨ _ hmem).resolve_right
        (not_le_of_gt (hbelow _ (Multiset.mem_map_of_mem _
          (Finset.mem_val.mpr (Finset.mem_univ j)))))
    rw [← hΨspectrum] at hocc
    obtain ⟨iHigh, _, hiHigh⟩ := Multiset.mem_map.mp hocc
    have hb := contentChain_nonzero_threshold_bounds μ hμ hc X δ hX hlow hweight h23
      Zfine Ichain rfl rfl Iraw rfl H hH hpos Λ hχ hΛ hraw hchain hℓ hwidth hgap
    have hnonzero : ∀ i : Fin (n + 1), c i ≠ 0 →
        (h ≤ |c i| → h ≤ (if c i < 0 then -((b).repr Ψ i).re else ((b).repr Ψ i).re)) ∧
        (|c i| < h → |((b).repr Ψ i).re| ≤ ℓ) := by
      intro i hi
      refine ⟨fun hh ↦ ?_, (hb i hi).2⟩
      rcases lt_or_gt_of_ne hi with hn | hp
      · have hn' : signedContent μ i < 0 := hn
        rw [if_pos hn]
        change h ≤ -(((originalNativeFullWeightBasis (n + 1)).repr
          (Add.add Zfine.parameter (originalContentParabolic (n + 1) μ hμ hc).rhoU)) i).re
        simpa only [gradingSign_of_neg hn', Int.cast_neg, Int.cast_one, neg_one_mul]
          using (hb i hi).1 hh
      · have hp' : 0 < signedContent μ i := hp
        rw [if_neg (not_lt_of_ge hp.le)]
        change h ≤ (((originalNativeFullWeightBasis (n + 1)).repr
          (Add.add Zfine.parameter (originalContentParabolic (n + 1) μ hμ hc).rhoU)) i).re
        simpa only [gradingSign_of_pos hp', Int.cast_one, one_mul]
          using (hb i hi).1 hh
    exact hno (threshold_proper_weaklyGood_realization_of_zero_low (n + 1) μ hμ hc X δ hX hlow hweight
      h23 hIrred Zfine (by linarith) (by linarith) hnonzero hzero ⟨iHigh, hiHigh.symm.le⟩)

end Nonzero

/-- Proposition 4.3 in every rank, including an all-zero fine grading.
All residual occurrence, minimum and parameter identifications, threshold
support and good-range inequalities are conclusions of the proof. -/
theorem original_proposition43
    (hIrred : ABPTV.GoodRangeSimple (P := originalSymplecticCartanPair m)
      (originalCompact_isLinearlyReductive m))
    (h41 : ∀ r : ℕ, (originalZeroFinePrincipalData r).Proposition41cStatement)
    (hunitary : ∀ hc : signedContent μ ≠ 0,
      Proposition43UnitaryInputs m μ hμ X δ hX hlow hweight (symplecticTheorem23 m) hc)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation m) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation m) (originalNativeCompactWeightData m) X, v ≠ 0 → 0 < (H.toForm v v).re)
    (hno : ¬ ABPTV.HasProperWeaklyGood (P := originalSymplecticCartanPair m)
      (originalCompact_isLinearlyReductive m) X)
    (Λ : proposition43FullDual m)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan m μ hμ).centralCharacter Λ))
    (hΛ : ∀ i, ((originalNativeFullWeightBasis m).repr Λ i).im = 0)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hgap : ∀ i, |((originalNativeFullWeightBasis m).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis m).repr Λ i).re|)
    (hocc : h ∈ coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis m) Λ) :
    Proposition43Conclusion m μ hμ X δ hX hlow hweight (symplecticTheorem23 m) ℓ h := by
  constructor
  · intro hz
    exact zeroContent_original_high_split_exponent m μ hμ hz (h41 m) X δ hX hlow hweight Λ hχ hΛ h hocc
  · intro hc
    cases m with
    | zero => exact False.elim (hc (funext fun i ↦ Fin.elim0 i))
    | succ n =>
      exact original_proposition43_nonzero μ hμ hc X δ hX hlow hweight (symplecticTheorem23 (n + 1)) hIrred h41
        (hunitary hc) H hH hpos hno Λ hχ hΛ hℓ hwidth hgap hocc

end ClassicalFPP.SectionFour
