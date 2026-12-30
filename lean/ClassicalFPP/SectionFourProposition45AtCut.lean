import AlgebraicFPP.Symplectic.CanonicalRange
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SectionFourProposition45Proof
import ClassicalFPP.SectionFourMovingDatum
import Batteries.Tactic.OpenPrivate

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
  centralMovingSignInitialDatum_sign_count
  from ClassicalFPP.SectionFourProposition45Proof

private theorem exists_high_of_absoluteSpectrum_eq {r : ℕ}
    {x y : Module.Dual ℂ (originalNativeFullCartan r)} {h : ℝ}
    (he : coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) x =
      coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) y)
    (hh : ∃ i, h ≤ |((originalNativeFullWeightBasis r).repr y i).re|) :
    ∃ i, h ≤ |((originalNativeFullWeightBasis r).repr x i).re| := by
  obtain ⟨i, hi⟩ := hh
  have hm : |((originalNativeFullWeightBasis r).repr y i).re| ∈
      coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) y :=
    Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  rw [← he] at hm
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
  exact ⟨j, hj.symm ▸ hi⟩

private theorem gap_of_absoluteSpectrum_eq {r : ℕ}
    {x y : Module.Dual ℂ (originalNativeFullCartan r)} {ℓ h : ℝ}
    (he : coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) x =
      coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) y)
    (hg : ∀ i, |((originalNativeFullWeightBasis r).repr y i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis r).repr y i).re|) :
    ∀ i, |((originalNativeFullWeightBasis r).repr x i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis r).repr x i).re| := by
  intro i
  have hm : |((originalNativeFullWeightBasis r).repr x i).re| ∈
      coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) x :=
    Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  rw [he] at hm
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
  rw [← hj]
  exact hg j

section Proposition45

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
  (h23 : ∀ r : ℕ, ABPTV.Theorem23Statement (originalSymplecticCartanPair r))

local notation "I_f" hf =>
  originalContentBottomLayerInput n μ hμ hf X δ hX hδ hwt
local notation "Z_f" hf => ABPTV.BottomLayerInput.selectedLevi (I_f hf) (h23 n)
set_option quotPrecheck false in
local notation "Ψ" hf => (Z_f hf).parameter + (originalContentParabolic n μ hμ hf).rhoU

local notation "c" => centralContentValue ∘ signedContent μ
local notation "r" => Finset.card (contentLevelIndexSet c 0)
local notation "d₀" => c ∘ Equiv.symm (zeroContentProductAxes c) ∘ Sum.inr
local notation "hd₀" => zeroContentProductAxes_zero_grading c
local notation "I_c" hc => centralContentBottomLayerInput n μ hμ hc X δ hX hδ hwt
local notation "η" => centralContentFactorWeight μ
local notation "hη" => centralContentFactorWeight_antitone μ hμ
local notation "Dᵣ" => originalNativeCompactWeightData r
local notation "ωᵣ" => originalNativeCompactWeight r
local notation "Xᵈ" => centralDualObject n X
local notation "δᵈ" => centralDualCompactType δ
local notation "μᵈ" => dualWeight μ
local notation "hμᵈ" => dualWeight_antitone μ hμ
local notation "hXᵈ" => centralDualObject_irreducible n X hX
local notation "hδᵈ" => centralDualHC_lowest n X δ hδ
local notation "hwtᵈ" => centralDualCompact_highest_integral n δ μ hwt

variable (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (Nat.succ m)) X) (hH : H.Nondegenerate)
  (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (Nat.succ m)) (originalNativeCompactWeightData (Nat.succ m)) X, v ≠ 0 → 0 < (H.toForm v v).re)
  (Λ : Module.Dual ℂ (originalNativeFullCartan (Nat.succ m)))
  (hΛ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan (Nat.succ m) μ hμ).centralCharacter Λ))
  (hΛreal : ∀ i, ((originalNativeFullWeightBasis (Nat.succ m)).repr Λ i).im = 0)
  {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
  (hgap : ∀ i, |((originalNativeFullWeightBasis (Nat.succ m)).repr Λ i).re| ≤ ℓ ∨
    h ≤ |((originalNativeFullWeightBasis (Nat.succ m)).repr Λ i).re|)
  (hu : ∀ hf : signedContent μ ≠ 0,
    @Proposition43UnitaryInputs (Nat.succ m) μ hμ X δ hX hδ hwt (h23 (Nat.succ m)) hf)

def Proposition45WholeConclusionAtCut : Prop :=
  ∃ (s j b : ℕ) (hlen : 2 * s + j + b = n),
    ((∃ hform : ∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
      CentralMovingSignChoiceAtCut μ hμ hlen hform X ℓ h (Proposition45WholeDetection μ X δ H s j b false)) ∨
    (∃ hform : ∀ i, μᵈ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
      CentralMovingSignChoiceAtCut μᵈ hμᵈ hlen hform Xᵈ ℓ h (Proposition45WholeDetection μ X δ H s j b true)))

/-- The proper-cut case chooses the two actual factors of the
selected Levi module and its product lowest type before choosing
the oriented ordinary quotient of its central factor. -/
def Proposition45CentralCutConclusionAtCut (hc : c ≠ 0) : Prop :=
  ∃ (S : CentralContentSelectedFactors μ hμ hc ((I_c hc).selectedLevi (h23 n)))
    (L : CentralCutLowestProduct μ hμ hc δ hX hδ hwt (h23 n) S),
    let Y := zeroGradeObject d₀ hd₀ S.W S.W_harishChandra
    let δ₀ := zeroGradeCompactType d₀ hd₀ L.central
    ∃ (s j b : ℕ) (hlen : 2 * s + j + b = r),
      ((∃ hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
        CentralMovingSignChoiceAtCut η hη hlen hform Y ℓ h (Proposition45CutDetection μ X H Y δ₀ s j b false)) ∨
      (∃ hform : ∀ i, dualWeight η i =
          if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
        CentralMovingSignChoiceAtCut (dualWeight η) (dualWeight_antitone η hη) hlen hform
          (centralDualObject r Y) ℓ h (Proposition45CutDetection μ X H Y δ₀ s j b true)))

omit h23 in
include hH hpos Λ hΛ hΛreal hℓ hwidth hgap in
/-- The moving set is nonempty for the same ordinary quotient on which
the sign case of Proposition 4.5 is tested. -/
theorem original_proposition45_at_cut
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (hirr : ABPTV.GoodRangeSimple («P» := originalSymplecticCartanPair (Nat.succ m))
      (originalCompact_isLinearlyReductive (Nat.succ m)))
    (hU : ∀ (content : Fin n → ℝ) (a : ℝ) (ha : 0 < a),
      (∃ i, |content i| = a) → ContentLevelUnitaryTheorems content a ha)
    (hno : ¬ ABPTV.HasProperWeaklyGood («P» := originalSymplecticCartanPair (Nat.succ m))
      (originalCompact_isLinearlyReductive (Nat.succ m)) X)
    (hocc : h ∈ coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis n) Λ) :
    (c = 0 → Proposition45WholeConclusionAtCut μ hμ X δ H (ℓ := ℓ) (h := h)) ∧
    (∀ hc : c ≠ 0, Proposition45CentralCutConclusionAtCut μ hμ X δ hX hδ hwt
      symplecticTheorem23 H hc (ℓ := ℓ) (h := h)) := by
  let h23 := symplecticTheorem23
  have h44 := original_lemma44 hSRV
  have hunitary (hf : signedContent μ ≠ 0) :
      @Proposition43UnitaryInputs (Nat.succ m) μ hμ X δ hX hδ hwt (h23 n) hf :=
    proposition43UnitaryInputs_of_classification n μ hμ X δ hX hδ hwt (h23 n) hf H hH hU Λ hΛ hΛreal
  obtain ⟨⟨s, j, b, ν, hν, _, hlen, hnormal, _⟩, _, _⟩ := h44 n μ hμ
  have hwidth' : ℓ < h := by linarith only [hwidth]
  have hlarge : ∃ i, h ≤ |((originalNativeFullWeightBasis n).repr Λ i).re| := by
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hocc
    exact ⟨i, hi.symm.le⟩
  constructor
  · intro hc
    let hr := proposition45_whole_rank μ hc
    have hlen' := hlen.trans hr
    have hhalf := proposition45_whole_half_bound μ hμ X δ hX hδ hwt h23
      H hH hpos Λ hΛ hΛreal hℓ hwidth hgap hunitary hlen'
    have hdetect : Proposition45ForWhole μ hμ X δ hX hδ hwt h23 H Λ (h := h) :=
      proposition45_whole_detection
        (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) μ hμ X δ hX hδ hwt h23 H hH hpos Λ hΛ hΛreal
        hℓ hwidth hgap hunitary h44 hc
    unfold Proposition45WholeConclusionAtCut
    refine ⟨s, j, b, hlen', ?_⟩
    rcases hν with hν | hν
    · have hform (i : Fin n) : μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
        simpa only [hν, proposition45_whole_central μ hc, Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast]
          using hnormal (Fin.cast hr.symm i)
      refine Or.inl ⟨hform, centralMovingSignChoice_at_cut_of_classification μ hμ hlen' hform hSRV
        X (h23 n) δ hX hδ hwt Λ hΛ hΛreal hwidth' (hhalf.1 hform) hgap hlarge _ ?_⟩
      intro start hinit
      have hj := centralMovingSignInitialDatum_sign_count μ hμ hlen' hform X (h23 n) δ hX hδ hwt Λ h hinit
      exact hdetect hj hlen' false start ⟨hform, hinit⟩
    · have hform (i : Fin n) : μᵈ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
        have he : Fin.cast hr (Fin.cast hr.symm i).rev = i.rev := by
          simpa only [Fin.cast_cast, Fin.cast_eq_self] using Fin.cast_rev (Fin.cast hr.symm i) hr
        simpa only [hν, dualWeight, proposition45_whole_central μ hc, he, Fin.val_cast]
          using hnormal (Fin.cast hr.symm i)
      obtain ⟨reflectedParameter, «hλ», «hλreal», hspec⟩ :=
        centralDualHC_real_parameter μ hμ X Λ hΛ hΛreal
      have hmov := exists_high_of_absoluteSpectrum_eq hspec hlarge
      refine Or.inr ⟨hform, centralMovingSignChoice_at_cut_of_classification μᵈ hμᵈ hlen' hform hSRV
        Xᵈ (h23 n) δᵈ hXᵈ hδᵈ hwtᵈ reflectedParameter «hλ» «hλreal»
        hwidth' (hhalf.2 hform) (gap_of_absoluteSpectrum_eq hspec hgap) hmov _ ?_⟩
      intro start hinit
      have hj := centralMovingSignInitialDatum_sign_count μᵈ hμᵈ hlen' hform
        Xᵈ (h23 n) δᵈ hXᵈ hδᵈ hwtᵈ reflectedParameter h hinit
      exact hdetect hj hlen' true start ⟨hform, reflectedParameter, «hλ», hinit⟩
  · intro hc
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
    have haxis := original_proposition43_high_restored_zero_axis μ hμ hf X δ hX hδ hwt
      (h23 n) hirr (hunitary hf) H hH hpos hno Λ hΛ hΛreal hℓ
      (by linarith only [hwidth]) hgap hocc
    have hmove : ∃ i, h ≤ |((originalNativeFullWeightBasis r).repr ψ i).re| :=
      centralFactor_exists_high_of_zero_content μ
        (Zf.parameter + (originalContentParabolic n μ hμ hf).rhoU) haxis
    have hlow := proposition45_half_bound μ hμ X δ hX hδ hwt h23
      hf (hunitary hf) H hH hpos Λ hΛ hΛreal hℓ hwidth hgap
    have hdetect := proposition45_for_central_cut
      (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) μ hμ X δ hX hδ hwt h23 H hH hpos
      Λ hΛ hΛreal hℓ hwidth hgap hunitary h44 hc
    let hr := centralContentValue_zero_card μ
    have hlen' := hlen.trans hr.symm
    unfold Proposition45CentralCutConclusionAtCut
    refine ⟨S, L, s, j, b, hlen', ?_⟩
    rcases hν with hν | hν
    · have hform (i : Fin r) : η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
        simpa only [hν, centralContentFactorWeight, Function.comp_apply, Fin.val_cast]
          using hnormal (Fin.cast hr i)
      have hhalf := centralFineRestoredHalfBound_of_central_cut μ hμ hf hc Z S
        (h23 n) (h23 r) δ hX hδ hwt Zf hlen' hform
        δ₀ hY L.lowestCentral L.highestCentral hlow
      refine Or.inl ⟨hform, centralMovingSignChoice_at_cut_of_classification η hη hlen' hform hSRV
        Y (h23 r) δ₀ hY L.lowestCentral L.highestCentral ψ hψ hψreal hwidth' hhalf hgψ hmove _ ?_⟩
      intro start hinit
      have hj := centralMovingSignInitialDatum_sign_count η hη hlen' hform
        Y (h23 r) δ₀ hY L.lowestCentral L.highestCentral ψ h hinit
      exact hdetect hf S L hj hlen' false start ⟨hform, hinit⟩
    · let η' := dualWeight η
      let hη' := dualWeight_antitone η hη
      have hform (i : Fin r) : η' i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
        have he : (Fin.cast hr i).rev = Fin.cast hr i.rev := (Fin.cast_rev i hr).symm
        simpa only [hν, dualWeight, η', centralContentFactorWeight, Function.comp_apply, he, Fin.val_cast]
          using hnormal (Fin.cast hr i)
      let Y' := centralDualObject r Y
      let δ' := centralDualCompactType δ₀
      let hY' := centralDualObject_irreducible r Y hY
      let hlow' := centralDualHC_lowest r Y δ₀ L.lowestCentral
      let hwt' := centralDualCompact_highest_integral r δ₀ η L.highestCentral
      obtain ⟨reflectedParameter, «hλ», «hλreal», hspec⟩ :=
        centralDualHC_real_parameter η hη Y ψ hψ hψreal
      have hmov := exists_high_of_absoluteSpectrum_eq hspec hmove
      have hhalf := reflected_half_bound_of_selected_central_factor μ hμ hf hc Z S
        (h23 n) (h23 r) δ hX hδ hwt Zf hlen' hform
        δ₀ hY L.lowestCentral L.highestCentral hlow
      refine Or.inr ⟨hform, centralMovingSignChoice_at_cut_of_classification η' hη' hlen' hform hSRV
        Y' (h23 r) δ' hY' hlow' hwt' reflectedParameter «hλ» «hλreal» hwidth' hhalf (gap_of_absoluteSpectrum_eq hspec hgψ) hmov _ ?_⟩
      intro start hinit
      have hj := centralMovingSignInitialDatum_sign_count η' hη' hlen' hform
        Y' (h23 r) δ' hY' hlow' hwt' reflectedParameter h hinit
      exact hdetect hf S L hj hlen' true start ⟨hform, reflectedParameter, «hλ», hinit⟩

end Proposition45
end ClassicalFPP.SectionFour
