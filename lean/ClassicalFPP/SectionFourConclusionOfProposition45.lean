import AlgebraicFPP.Symplectic.CanonicalRange
import AlgebraicFPP.Symplectic.Form
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SectionFourConclusion
import ClassicalFPP.SectionFourLemma44Theorem
import ClassicalFPP.SectionFourProposition45Proof

/-! Specialization of the Section 4 conclusion to the statement of Proposition 4.5. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

private theorem lines_of_choice {r s j b : ℕ} {η : Fin r → ℤ} {hη : Antitone η}
    {hlen : 2 * s + j + b = r}
    {hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1}
    {Y : HC.{0} (splitSymplecticPresentation r).pair}
    {h : ℝ} {D : MovingSignInitialQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) → Prop} {T : Prop}
    (hc : CentralMovingSignChoice η hη hlen hform Y h D) (f : ∀ q, D q → T) :
    ∃ L, NormalLines Y η hη L ∧ (L.SignMoves h → T) := by
  unfold CentralMovingSignChoice at hc
  split at hc
  · rename_i hp
    obtain ⟨J, Z, S, ν, hJ, hd, hj, hr, hn, hD, hq, detect⟩ := hc
    let hs : 2 * s ≤ r := by omega
    refine ⟨⟨centralOrdinaryLineIndices (n := r) s,
      fun i ↦ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val, S⟩,
      ⟨s, j, b, hlen, hform, ?_⟩, ?_⟩
    · rw [dif_pos hp]
      exact ⟨J, Z, S, ν, hJ, hd, hj, hr, hn, hD, hq, rfl⟩
    · rintro ⟨i, hi, hx⟩
      exact f _ (detect ⟨i, (mem_centralSignRayLines ..).mpr hx, hi⟩)
  · rename_i hp
    obtain ⟨S, ν, hd, hr, hq, detect⟩ := hc
    refine ⟨⟨Fin r, fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re, S.val⟩,
      ⟨s, j, b, hlen, hform, ?_⟩, ?_⟩
    · rw [dif_neg hp]
      exact ⟨S, ν, hd, hr, hq, rfl⟩
    · rintro ⟨i, hi, hx⟩
      exact f _ (detect ⟨i, (mem_zeroSignRayLines ..).mpr hx, hi⟩)

variable {m : ℕ}
local notation "n" => Nat.succ m
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "B" => originalNativeFullWeightBasis n

variable (μ : Fin (Nat.succ m) → ℤ) (hμ : Antitone μ)
    (X : HC.{0} (splitSymplecticPresentation (Nat.succ m)).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m))) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).IsIrreducible)
    (hδ : (originalNativeCompactWeightData (Nat.succ m)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).coaction δ)
    (hw : (originalNativeCompactWeightData (Nat.succ m)).IsHighestWeight δ (originalNativeCompactWeight (Nat.succ m) (fun i ↦ (μ i : ℂ))))
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (hU : ∀ (f : Fin (Nat.succ m) → ℝ) (a : ℝ) (ha : 0 < a),
      (∃ i, |f i| = a) → ContentLevelUnitaryTheorems f a ha)

include hSRV hU in
/-- The ordinary parameter is chosen before the test for a moving sign.
Both orientations use the original ambient Hermitian form. -/
theorem selectedLines_of_proposition45
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (Λ : (originalLowestPositiveCartan n μ hμ).DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hno : ¬ ABPTV.HasProperWeaklyGood («P» := originalSymplecticCartanPair (Nat.succ m))
      (originalCompact_isLinearlyReductive (Nat.succ m)) X) (hout : Λ.OutsideFPP)
    (F : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (Nat.succ m)) X) (hF : F.Nondegenerate) (hp : F.PositiveOnFirstNoncompactLevel D)
    ⦃ℓ h : ℝ⦄ (gap : AbsoluteSpectralGap (Set.range fun i ↦ |((B).repr Λ.val.val i).re|) ℓ h) :
    ∃ L, SelectedLines μ hμ X δ hX hδ hw (symplecticTheorem23 n) L ∧
      (L.SignMoves h → IndefiniteOn F.toForm (ABPTV.firstLevel (splitSymplecticPresentation (Nat.succ m)) D X)) := by
  obtain ⟨i, hi⟩ := gap.upper_mem
  have hr := (native_absolute_gap (originalLowestPositiveCartan n μ hμ) B
    (originalNativeFull_rootSystem_range n) 0 Λ hout).1
  obtain ⟨whole, cut⟩ := original_proposition45
    (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) (μ := μ) (hμ := hμ) (X := X) (δ := δ)
    (hX := hX) (hδ := hδ) (hwt := hw) (H := F) (hH := hF)
    (hpos := hp) (Λ := Λ.val.val) (hΛ := hχ) (hΛreal := hr)
    (hℓ := gap.nonneg) (hwidth := gap.width) (hgap := fun k ↦ gap.separates _ ⟨k, rfl⟩)
    hSRV hU hno (Multiset.mem_map.mpr ⟨i, by simp, hi⟩)
  unfold SelectedLines
  by_cases hc : centralContentValue ∘ signedContent μ ≠ 0
  case' pos =>
    simp only [dif_pos hc]
    obtain ⟨S, _, _, _, _, _, ⟨_, choice⟩ | ⟨_, choice⟩⟩ := cut hc
  case' neg =>
    simp only [dif_neg hc]
    obtain ⟨_, _, _, _, ⟨_, choice⟩ | ⟨_, choice⟩⟩ := whole (not_not.mp hc)
  all_goals
    obtain ⟨L, hL, hs⟩ := lines_of_choice choice
      (T := IndefiniteOn F.toForm (ABPTV.firstLevel (splitSymplecticPresentation (Nat.succ m)) D X))
      (by rintro _ ⟨_, _, _, _, _, hI⟩; exact hI)
    refine ⟨L, ?_, hs⟩
    try refine Exists.intro S ?_
    first | exact .inl hL | exact .inr hL

end ClassicalFPP.SectionFour
