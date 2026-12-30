import AlgebraicFPP.Symplectic.CanonicalRange
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SectionFourOrdinaryPlaneChamberCharacter
import ClassicalFPP.SectionFourCentralZeroFineClassification
import ClassicalFPP.SectionFourCentralCutParameter
import ClassicalFPP.SectionFourProposition43Theorem

/-! A high coordinate of a prescribed ordinary quotient belongs to a line
when the two infinitesimal coordinates on every discrete plane are low. -/

noncomputable section
open Langlands.HarishChandra

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.OrdinaryInduction
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The spectral comparison in the absence of discrete planes. -/
theorem exists_high_ordinary_line_of_split_spectrum {n : ℕ}
    (Λ : Module.Dual ℂ (originalNativeFullCartan n)) (ν : Module.Dual ℂ (Fin n → ℂ))
    (hspec : coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis n) Λ =
      Finset.univ.val.map (fun i ↦ (ZeroFinePrincipalData.splitCoordinate ν i).re))
    {h : ℝ} (hhigh : ∃ i, h ≤ |((originalNativeFullWeightBasis n).repr Λ i).re|) :
    ∃ i, h ≤ (ZeroFinePrincipalData.splitCoordinate ν i).re := by
  obtain ⟨i, hi⟩ := hhigh
  have hm : |((originalNativeFullWeightBasis n).repr Λ i).re| ∈
      coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis n) Λ :=
    Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  rw [hspec] at hm
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
  exact ⟨j, hj.symm ▸ hi⟩

section Planes

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hp : 0 < s)
    (η : Fin n → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "G" => centralOriginalCartanGeometry s hs hp η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.leviPair.Presentation :=
  J.leviPresentation

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.cartanPair.Presentation :=
  J.cartanPresentation
local notation "P" => centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform
local notation "C" => centralLinearLeviCoordinates s hs hp η hη hlen hform
local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "D" => originalNativeFullWeightBasis n

variable (J : SRV.InductionGeometry
    (centralOriginalCartanGeometry s hs hp η hη hlen hform)
    (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
    (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η))

/-- For the same ordinary quotient, a high absolute infinitesimal
coordinate above all discrete planes is a high ordinary line exponent. -/
theorem centralOrdinaryPlaneQuotient_exists_high_line
    {Z : Representations.{0} J.leviPair} {γ : GroupLike ℂ O}
    (R : DiscretePlaneTensorRealization Z (fun _ : LinearLeviPlaneIndices Fib ↦ 2)
      (LinearLeviCoordinates.plane Fib P C) (C).compact γ)
    (ν : Module.Dual ℂ (G).splitSpace)
    {X : Representations.{0} (originalSymplecticCartanPair n).pairCoordinates}
    (q : J.data.ordinaryFrom Z ν ⟶ X) (hq : Function.Surjective (Representations.linearMap q))
    (v : X.V) (hv : v ≠ 0) (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hΛ : HasInfinitesimalCharacter X.action
      ((originalLowestPositiveCartan n η hη).centralCharacter Λ))
    (hreal : ∀ i, ((D).repr Λ i).im = 0) {ℓ h : ℝ} (hgap : ℓ < h)
    (hn : ∀ i, 0 ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i)
    (hplane : ∀ i : Fin (n - s), i.val < s →
      |centralOrdinaryFactorExponent hs hp η hη hlen hform ν i| + 1 / 2 ≤ ℓ)
    (hhigh : ∃ i, h ≤ |((D).repr Λ i).re|) :
    ∃ i : centralOrdinaryLineIndices (n := n) s,
      h ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val := by
  let lam₁ := centralOrdinaryPlaneInfinitesimalParameter hs hp η hη hlen hform J ν (fun _ ↦ true)
  let lam₀ := lam₁.comp (centralNativeFullCartanEquiv s hs).toLinearMap
  let C₀ := originalLowestPositiveCartan n η hη
  obtain ⟨H, hH, hc, hline⟩ :=
    centralOrdinaryPlaneQuotient_nativeParameter hs hp η hη hlen hform J R ν q hq
  have he : (PositiveCartan.mk (originalNativeFullCartan n) H hH).centralCharacter lam₀ =
      C₀.centralCharacter Λ := by
    ext u
    exact smul_left_injective ℂ hv ((hc u v).symm.trans (hΛ u v))
  have hspectrum := (coordinateSquares_real_and_absolute D lam₀ Λ
    (nativeChambers_coordinateSquares_of_character n H C₀.positiveElement
      hH C₀.regular lam₀ Λ he) hreal).2
  obtain ⟨i, hi⟩ := hhigh
  have hm : |((D).repr Λ i).re| ∈ coordinateAbsoluteRealSpectrum D Λ :=
    Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  rw [← hspectrum] at hm
  obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hm
  have hh : h ≤ |((D).repr lam₀ a).re| := ha.symm ▸ hi
  have low (k : Fin s) (i) (hi : i = centralOrdinaryPlaneAxis hs k ∨
      i = (centralOrdinaryPlaneAxis hs k).rev) : |((D).repr lam₀ i).re| ≤ ℓ := by
    obtain ⟨h₁, h₂⟩ :=
      centralOrdinaryPlaneInfinitesimalParameter_plane hs hp η hη hlen hform J ν (fun _ ↦ true) k
    let u := (centralLinearLeviPlaneEquiv s hs hp hlen k).val
    let t := centralOrdinaryFactorExponent hs hp η hη hlen hform ν u
    have hb : |t| + 1 / 2 ≤ ℓ := hplane u k.isLt
    rcases hi with rfl | rfl
    · change (lam₁ ((centralCommonCartanCoordinates s hs).symm
        (Pi.single (centralOrdinaryPlaneAxis hs k) 1))).re = t + 1 / 2 at h₁
      rw [show lam₀ = lam₁.comp (centralNativeFullCartanEquiv s hs).toLinearMap from rfl,
        commonNativeParameter_weightCoordinate hs, h₁]
      exact (abs_add_le t (1 / 2)).trans (by simpa using hb)
    · change (lam₁ ((centralCommonCartanCoordinates s hs).symm
        (Pi.single (centralOrdinaryPlaneAxis hs k).rev 1))).re = t - 1 / 2 at h₂
      rw [show lam₀ = lam₁.comp (centralNativeFullCartanEquiv s hs).toLinearMap from rfl,
        commonNativeParameter_weightCoordinate hs, h₂]
      exact (abs_sub t (1 / 2)).trans (by simpa using hb)
  have ha₁ : s ≤ a.val := by
    refine Nat.le_of_not_gt fun hs' ↦ ?_
    exact (not_le_of_gt hgap) (hh.trans (low ⟨a.val, hs'⟩ a (Or.inl (Fin.ext rfl))))
  have ha₂ : a.val < n - s := by
    refine Nat.lt_of_not_ge fun hs' ↦ ?_
    have hre : a.rev.val < s := by rw [Fin.val_rev]; have := a.isLt; omega
    have he : (centralOrdinaryPlaneAxis hs (⟨a.rev.val, hre⟩ : Fin s)).rev = a :=
      (congrArg Fin.rev (Fin.ext rfl : centralOrdinaryPlaneAxis hs ⟨a.rev.val, hre⟩ = a.rev)).trans
        (Fin.rev_rev _)
    exact (not_le_of_gt hgap) (hh.trans (low ⟨a.rev.val, hre⟩ a (Or.inr he.symm)))
  let i : centralOrdinaryLineIndices (n := n) s := ⟨⟨a.val, ha₂⟩, ha₁⟩
  have hz : signOrdinaryLineAxis s hs i = a := Fin.ext rfl
  rw [← hz, hline i, abs_of_nonneg (hn i.val)] at hh
  exact ⟨i, hh⟩

end Planes
/-- A high coordinate with zero fine content survives restriction to
the central factor, whose axes have absolute content at most one half. -/
theorem centralFactor_exists_high_of_zero_content {n : ℕ} (μ : Fin n → ℤ)
    (Ψ : Module.Dual ℂ (originalNativeFullCartan n)) {h : ℝ}
    (hhigh : ∃ i, signedContent μ i = 0 ∧ h ≤ |((originalNativeFullWeightBasis n).repr Ψ i).re|) :
    let c := centralContentValue ∘ signedContent μ
    ∃ i : Fin (contentLevelIndexSet c 0).card, h ≤ |((originalNativeFullWeightBasis _).repr
      (zeroFactorFullParameter c Ψ) i).re| := by
  intro c
  obtain ⟨i, hz, hi⟩ := hhigh
  have hrange : i ∈ Set.range (contentLevelIndex c 0) := by
    rw [contentLevelIndex, Finset.range_orderEmbOfFin]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change centralContentValue (signedContent μ i) = 0
    norm_num [centralContentValue, hz]
  obtain ⟨j, rfl⟩ := hrange
  exact ⟨j, by rw [zeroFactorFullParameter_coordinates]; exact hi⟩

set_option Elab.async false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 5000000

private abbrev RestoredFullDual (n : ℕ) := Module.Dual ℂ (originalNativeFullCartan n)

set_option quotPrecheck false in
/-- The contradiction of Proposition 4.3 yields a high coordinate on
the zero-content axes of the restored fine character itself. -/
theorem original_proposition43_high_restored_zero_axis
    {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
    (X : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1))) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).IsIrreducible)
    (hlow : (originalNativeCompactWeightData (n + 1)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction δ)
    (hweight : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))
    (hIrred : ABPTV.GoodRangeSimple («P» := originalSymplecticCartanPair (n + 1))
      (originalCompact_isLinearlyReductive (n + 1)))
    (hunitary : Proposition43UnitaryInputs (n + 1) μ hμ X δ hX hlow hweight h23 hc)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X,
      v ≠ 0 → 0 < (H.toForm v v).re)
    (hno : ¬ ABPTV.HasProperWeaklyGood («P» := originalSymplecticCartanPair (n + 1))
      (originalCompact_isLinearlyReductive (n + 1)) X)
    (Λ : RestoredFullDual (n + 1))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan (n + 1) μ hμ).centralCharacter Λ))
    (hΛ : ∀ i, ((originalNativeFullWeightBasis (n + 1)).repr Λ i).im = 0)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hgap : ∀ i, |((originalNativeFullWeightBasis (n + 1)).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis (n + 1)).repr Λ i).re|)
    (hocc : h ∈ coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis (n + 1)) Λ) :
    let I := originalContentBottomLayerInput (n + 1) μ hμ hc X δ hX hlow hweight
    ∃ i, signedContent μ i = 0 ∧
      h ≤ |((originalNativeFullWeightBasis (n + 1)).repr
        ((I.selectedLevi h23).parameter + (originalContentParabolic (n + 1) μ hμ hc).rhoU) i).re| := by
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
    ABPTV.BottomLayerInput.selectedLevi («C» := Cfine) (X := X) I₀ h23
  let Ψ : RestoredFullDual (n + 1) := Zfine.parameter + Qfine.rhoU
  let b := originalNativeFullWeightBasis (n + 1)

  change ∃ i, c i = 0 ∧ h ≤ |(b.repr Ψ i).re|
  have hspectrum := (originalContent_corresponding_real_absoluteSpectrum (n + 1) μ hμ hc
    Cfine X hX I₀.weight I₀.lambdaA Zfine Λ hχ hΛ).2
  by_contra hn
  have hgapΨ : ∀ x ∈ coordinateAbsoluteRealSpectrum b Ψ, x ≤ ℓ ∨ h ≤ x := by
    rw [hspectrum, coordinateAbsoluteRealSpectrum]
    exact Multiset.forall_mem_map_iff.mpr (fun i _ ↦ hgap i)
  have hzero (i : Fin (n + 1)) (hi : c i = 0) : |(b.repr Ψ i).re| ≤ ℓ :=
    (hgapΨ _ (Multiset.mem_map.mpr ⟨i, by simp, rfl⟩)).resolve_right fun hh ↦ hn ⟨i, hi, hh⟩
  rw [← hspectrum] at hocc
  obtain ⟨iHigh, _, hiHigh⟩ := Multiset.mem_map.mp hocc
  have hb := contentChain_nonzero_threshold_bounds μ hμ hc X δ hX hlow hweight h23
    Zfine Ichain rfl rfl Iraw rfl H hH hpos Λ hχ hΛ hunitary.1 hunitary.2 hℓ hwidth hgap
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
      simpa only [gradingSign_of_pos hp', Int.cast_one, one_mul] using (hb i hi).1 hh
  exact hno (threshold_proper_weaklyGood_realization_of_zero_low (n + 1) μ hμ hc X δ hX hlow hweight
    h23 hIrred Zfine (by linarith) (by linarith) hnonzero hzero ⟨iHigh, hiHigh.symm.le⟩)

end ClassicalFPP.SectionFour
