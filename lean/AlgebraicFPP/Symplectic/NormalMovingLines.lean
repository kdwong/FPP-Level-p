import AlgebraicFPP.Symplectic.MovingAxis
import ClassicalFPP.SectionFourConclusionAtCut
import Batteries.Tactic.OpenPrivate

/-! The ordinary quotient in a prescribed orientation of the central row. -/

noncomputable section
open Langlands.HarishChandra

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open Representation UniversalEnvelopingAlgebra
open MeasureTheory
open AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped TensorProduct ComplexConjugate MonoidAlgebra InnerProductSpace

set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

open scoped MovingSignInstances
attribute [local instance 100] LieRing.ofAssociativeRing
set_option Elab.async false
set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

open private proposition45_whole_rank proposition45_whole_central proposition45_whole_half_bound
  proposition45_whole_detection proposition45_for_central_cut proposition45_half_bound
  centralMovingSignInitialDatum_sign_count from ClassicalFPP.SectionFourProposition45Proof
open private exists_high_of_absoluteSpectrum_eq from ClassicalFPP.SectionFourProposition45AtCut
open private movingLines_of_choice from ClassicalFPP.SectionFourConclusionAtCut

variable {m : ℕ}
local notation "n" => Nat.succ m
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "A" => compactSymplecticCoordinateAlgebra n
open Representations

variable (μ : Fin (Nat.succ m) → ℤ) (hμ : Antitone μ)
  (X : HC.{0} (splitSymplecticPresentation (Nat.succ m)).pair)
  (δ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m))) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).IsIrreducible)
  (hδ : (originalNativeCompactWeightData (Nat.succ m)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).coaction δ)
  (hwt : (originalNativeCompactWeightData (Nat.succ m)).IsHighestWeight δ (originalNativeCompactWeight (Nat.succ m) (fun i ↦ (μ i : ℂ))))

local notation "I_f" hf =>
  originalContentBottomLayerInput n μ hμ hf X δ hX hδ hwt

variable (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (Nat.succ m)) X) (hH : H.Nondegenerate)
  (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (Nat.succ m)) (originalNativeCompactWeightData (Nat.succ m)) X, v ≠ 0 → 0 < (H.toForm v v).re)
  (Λ : Module.Dual ℂ (originalNativeFullCartan (Nat.succ m)))
  (hΛ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan (Nat.succ m) μ hμ).centralCharacter Λ))
  (hΛreal : ∀ i, ((originalNativeFullWeightBasis (Nat.succ m)).repr Λ i).im = 0)
  {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
  (hgap : ∀ i, |((originalNativeFullWeightBasis (Nat.succ m)).repr Λ i).re| ≤ ℓ ∨
    h ≤ |((originalNativeFullWeightBasis (Nat.succ m)).repr Λ i).re|)

local notation "c" => centralContentValue ∘ signedContent μ
local notation "r" => Finset.card (contentLevelIndexSet c 0)
local notation "d₀" => c ∘ Equiv.symm (zeroContentProductAxes c) ∘ Sum.inr
local notation "hd₀" => zeroContentProductAxes_zero_grading c
local notation "I_c" hc => centralContentBottomLayerInput n μ hμ hc X δ hX hδ hwt
local notation "η" => centralContentFactorWeight μ
local notation "hη" => centralContentFactorWeight_antitone μ hμ

include hH hpos Λ hΛ hΛreal hℓ hwidth hgap in
/-- Assume that the central row already has the indicated normal form.
The ordinary quotient of the central factor can then be taken in this
orientation. A large sign exponent forces indefiniteness on the ambient
first noncompact level. -/
theorem selectedNormalMovingLines
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (hU : ∀ (content : Fin n → ℝ) (a : ℝ) (ha : 0 < a),
      (∃ i, |content i| = a) → ContentLevelUnitaryTheorems content a ha)
    {s j b : ℕ} (hlen : 2 * s + j + b = centralRank μ)
    (hnormal : ∀ i, centralWeight μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (haxis : HasMovingZeroAxis μ hμ X h)
    (hocc : h ∈ coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis n) Λ) :
    ∃ L, SelectedLines μ hμ X δ hX hδ hwt (symplecticTheorem23 n) L (R := fun k ↦ @NormalLines k) ∧
      (∀ i, 0 ≤ L.x i ∧ (L.x i ≤ ℓ ∨ h ≤ L.x i)) ∧
      (∃ i, h ≤ L.x i) ∧ (L.SignMoves h →
        IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation n) D X)) := by
  let h23 := symplecticTheorem23
  have h44 := original_lemma44 hSRV
  have hunitary (hf : signedContent μ ≠ 0) :
      @Proposition43UnitaryInputs (Nat.succ m) μ hμ X δ hX hδ hwt (h23 n) hf :=
    proposition43UnitaryInputs_of_classification n μ hμ X δ hX hδ hwt (h23 n) hf H hH hU Λ hΛ hΛreal
  have hwidth' : ℓ < h := by linarith only [hwidth]
  have hlarge : ∃ i, h ≤ |((originalNativeFullWeightBasis n).repr Λ i).re| := by
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hocc
    exact ⟨i, hi.symm.le⟩
  unfold SelectedLines
  by_cases hc : c ≠ 0
  case neg =>
    simp only [dif_neg hc]
    replace hc := not_ne_iff.mp hc
    let hr := proposition45_whole_rank μ hc
    have hlen' := hlen.trans hr
    have hhalf := proposition45_whole_half_bound μ hμ X δ hX hδ hwt h23
      H hH hpos Λ hΛ hΛreal hℓ hwidth hgap hunitary hlen'
    have hdetect : Proposition45ForWhole μ hμ X δ hX hδ hwt h23 H Λ (h := h) :=
      proposition45_whole_detection
        (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) μ hμ X δ hX hδ hwt h23 H hH hpos Λ hΛ hΛreal
        hℓ hwidth hgap hunitary h44 hc
    have hform (i : Fin n) : μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
      simpa only [proposition45_whole_central μ hc, Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast]
        using hnormal (Fin.cast hr.symm i)
    have choice : CentralMovingSignChoiceAtCut μ hμ hlen' hform X ℓ h
        (Proposition45WholeDetection μ X δ H s j b false) := by
      refine centralMovingSignChoice_at_cut_of_classification μ hμ hlen' hform hSRV
        X (h23 n) δ hX hδ hwt Λ hΛ hΛreal hwidth' (hhalf.1 hform) hgap hlarge _ ?_
      intro start hinit
      have hj := centralMovingSignInitialDatum_sign_count μ hμ hlen' hform X (h23 n) δ hX hδ hwt Λ h hinit
      exact hdetect hj hlen' false start ⟨hform, hinit⟩
    exact movingLines_of_choice choice (by rintro _ ⟨_, _, _, _, _, hI⟩; exact hI)
  case pos =>
    simp only [dif_pos hc]
    let I := I_c hc
    let Z := I.selectedLevi (h23 n)
    obtain ⟨F, hF⟩ := (ABPTV.BottomLayerInput.selectedLevi_hermiticity I (h23 n)).mp ⟨H, hH⟩
    obtain ⟨S⟩ := centralContentSelectedFactors_exist μ hμ hc Z F hF
    obtain ⟨L⟩ := centralCutLowestProduct_exists μ hμ hc δ hX hδ hwt (h23 n) S
    let Y := zeroGradeObject d₀ hd₀ S.W S.W_harishChandra
    let δ₀ := zeroGradeCompactType d₀ hd₀ L.central
    let hY := zeroGradeObject_irreducible d₀ hd₀ S.W S.W_harishChandra S.W_irreducible
    have hf : signedContent μ ≠ 0 := by
      intro hz
      apply hc
      funext i
      norm_num [Function.comp_apply, congrFun hz i, centralContentValue]
    let Zf := ABPTV.BottomLayerInput.selectedLevi (I_f hf) (h23 n)
    let ψ := zeroFactorFullParameter c (Zf.parameter + (originalContentParabolic n μ hμ hf).rhoU)
    obtain ⟨hψ, hψreal, hgψ⟩ := centralContentSelectedFactor_real_character_gap μ hμ hf hc
      Z S δ hX hδ hwt Zf Λ hΛ hΛreal hgap
    obtain ⟨W, hw⟩ := haxis hf
    let ψ' := zeroFactorFullParameter c (W.parameter + (originalContentParabolic n μ hμ hf).rhoU)
    obtain ⟨hψ', hr'⟩ := centralContentSelectedFactor_real_character μ hμ hf hc
      Z S δ hX hδ hwt W Λ hΛ hΛreal
    have hbig : ∃ i, h ≤ |((originalNativeFullWeightBasis r).repr ψ' i).re| :=
      centralFactor_exists_high_of_zero_content μ
        (W.parameter + (originalContentParabolic n μ hμ hf).rhoU) hw
    have hmove : ∃ i, h ≤ |((originalNativeFullWeightBasis r).repr ψ i).re| := by
      letI : Nontrivial Y.obj.V := hY.1
      obtain ⟨v, hv⟩ := exists_ne (0 : Y.obj.V)
      let C := originalLowestPositiveCartan r η hη
      have e : C.centralCharacter ψ = C.centralCharacter ψ' :=
        AlgHom.ext fun z ↦ smul_left_injective ℂ hv ((hψ z v).symm.trans (hψ' z v))
      exact exists_high_of_absoluteSpectrum_eq
        (originalNative_centralCharacter_real_absoluteSpectrum r η hη ψ ψ' e hr').2 hbig
    have hlow := proposition45_half_bound μ hμ X δ hX hδ hwt h23
      hf (hunitary hf) H hH hpos Λ hΛ hΛreal hℓ hwidth hgap
    have hdetect := proposition45_for_central_cut
      (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) μ hμ X δ hX hδ hwt h23 H hH hpos
      Λ hΛ hΛreal hℓ hwidth hgap hunitary h44 hc
    let hr := centralContentValue_zero_card μ
    have hlen' := hlen.trans hr.symm
    have hform (i : Fin r) : η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
      simpa only [centralContentFactorWeight, Function.comp_apply, Fin.val_cast] using hnormal (Fin.cast hr i)
    have hhalf := centralFineRestoredHalfBound_of_central_cut μ hμ hf hc Z S
      (h23 n) (h23 r) δ hX hδ hwt Zf hlen' hform
      δ₀ hY L.lowestCentral L.highestCentral hlow
    have choice : CentralMovingSignChoiceAtCut η hη hlen' hform Y ℓ h
        (Proposition45CutDetection μ X H Y δ₀ s j b false) := by
      refine centralMovingSignChoice_at_cut_of_classification η hη hlen' hform hSRV
        Y (h23 r) δ₀ hY L.lowestCentral L.highestCentral ψ hψ hψreal hwidth' hhalf hgψ hmove _ ?_
      intro start hinit
      have hj := centralMovingSignInitialDatum_sign_count η hη hlen' hform
        Y (h23 r) δ₀ hY L.lowestCentral L.highestCentral ψ h hinit
      exact hdetect hf S L hj hlen' false start ⟨hform, hinit⟩
    obtain ⟨M, hM, hg, hm, hd⟩ := movingLines_of_choice choice
      (T := IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation n) D X))
      (by rintro _ ⟨_, _, _, _, _, hI⟩; exact hI)
    exact ⟨M, ⟨S, hM⟩, hg, hm, hd⟩

end ClassicalFPP.SectionFour
