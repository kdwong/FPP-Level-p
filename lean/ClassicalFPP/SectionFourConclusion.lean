import AlgebraicFPP.Symplectic.NormalMovingLines
import AlgebraicFPP.Symplectic.CanonicalRange
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SectionFourEnlargedInduction
import ClassicalFPP.SectionFourConclusionAtCut

/-! The split symplectic case of Theorem 1.1. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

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

include hX hδ hw hSRV hU in
/-- In the orientation of Lemma 4.4, a spectral gap and a moving
zero-content axis contradict positivity on the first noncompact level.
The two cases concern the same ordinary inducing character. -/
private theorem not_positive_of_oriented_central_row
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hord : OrdinaryCorrespondenceStatement HasSplitParameter scalarDiscreteParameter)
    (F : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (Nat.succ m)) X)
    (hF : F.Nondegenerate) (hp : F.PositiveOnFirstNoncompactLevel D)
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hr : ∀ i, ((B).repr Λ i).im = 0)
    {ℓ h : ℝ} (gap : AbsoluteSpectralGap (Set.range fun i ↦ |((B).repr Λ i).re|) ℓ h)
    (haxis : HasMovingZeroAxis μ hμ X h)
    {s j b : ℕ} (hlen : 2 * s + j + b = centralRank μ)
    (hform : CentralShape (centralWeight μ) s j b) : False := by
  obtain ⟨i, hi⟩ := gap.upper_mem
  obtain ⟨L, hL, hsep, hm, hs⟩ :=
    selectedNormalMovingLines
      (hIntegrals := hIntegrals) (hSplitImage := hSplitImage)
      (μ := μ) (hμ := hμ) (X := X) (δ := δ)
      (hX := hX) (hδ := hδ) (hwt := hw) (H := F) (hH := hF)
      (hpos := hp) (Λ := Λ) (hΛ := hχ) (hΛreal := hr)
      (hℓ := gap.nonneg) (hwidth := gap.width) (hgap := fun k ↦ gap.separates _ ⟨k, rfl⟩)
      hSRV hU hlen hform haxis (Multiset.mem_map.mpr ⟨i, by simp, hi⟩)
  have hi : IndefiniteOn F.toForm (ABPTV.firstLevel (splitSymplecticPresentation (Nat.succ m)) D X) := by
    by_cases hsign : L.SignMoves h
    · exact hs hsign
    exact enlarged_induction
      (hRelScalar := hRelScalar) (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) μ hμ X δ hX hδ hw hU
      hord
      F hF hp Λ hχ hr gap L hL hsep hsign hm
  obtain ⟨_, _, w, hw', _, hneg⟩ := hi
  exact (hp w hw' (by rintro rfl; simp at hneg)).not_gt hneg

include hX hδ hw hSRV hU in
/-- The conclusion of Section 4. The general classification and standard
intertwining theorems are explicit. Both alternatives use the same
ordinary data at the central cut. -/
theorem original_sectionFourConclusion
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hord : OrdinaryCorrespondenceStatement HasSplitParameter scalarDiscreteParameter)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (Nat.succ m)) X) (hH : H.Nondegenerate)
    (Λ : (originalLowestPositiveCartan n μ hμ).DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hno : ¬ ABPTV.HasProperWeaklyGood («P» := originalSymplecticCartanPair (Nat.succ m))
      (originalCompact_isLinearlyReductive (Nat.succ m)) X) (hout : Λ.OutsideFPP)
    (hirr : ABPTV.GoodRangeSimple («P» := originalSymplecticCartanPair (Nat.succ m))
      (originalCompact_isLinearlyReductive (Nat.succ m))) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (Nat.succ m)) D X) := by
  obtain ⟨hr, ℓ, h, gap⟩ := native_absolute_gap (originalLowestPositiveCartan n μ hμ) B
    (originalNativeFull_rootSystem_range n) 0 Λ hout
  by_contra hn
  obtain ⟨F, hF, hp⟩ := original_positive_of_not_indefinite H hH hn
  obtain ⟨i, hi⟩ := gap.upper_mem
  obtain ⟨haxis, haxis'⟩ := movingZeroAxis_both
    (μ := μ) (hμ := hμ) (X := X) (δ := δ)
    (hX := hX) (hδ := hδ) (hwt := hw) (H := F) (hH := hF)
    (hpos := hp) (Λ := Λ.val.val) (hΛ := hχ) (hΛreal := hr)
    (hℓ := gap.nonneg) (hwidth := gap.width) (hgap := fun k ↦ gap.separates _ ⟨k, rfl⟩)
    hirr hU hno (Multiset.mem_map.mpr ⟨i, by simp, hi⟩)
  obtain ⟨⟨s, j, b, hlen, hform⟩, _, _⟩ := original_lemma44_compact μ hμ
  rcases hform with hform | hform
  · exact not_positive_of_oriented_central_row μ hμ X δ hX hδ hw hSRV hU
      hRelScalar hIntegrals hSplitImage hord
      F hF hp Λ.val.val hχ hr gap haxis hlen hform
  obtain ⟨G, hG, he⟩ := centralDual_invariant_form X F hF
  have hg : G.PositiveOnFirstNoncompactLevel D := by
    intro v hv hv₀
    change 0 < (G.toForm v v).re
    rw [he]
    exact hp v (centralDual_firstLevel_le X hv) hv₀
  obtain ⟨ξ, hξ, hrξ, gapξ⟩ := centralDual_absolute_gap μ hμ X Λ.val.val hχ hr gap
  exact not_positive_of_oriented_central_row (dualWeight μ) (dualWeight_antitone μ hμ)
    (centralDualObject n X) (centralDualCompactType δ)
    (centralDualObject_irreducible n X hX) (centralDualHC_lowest n X δ hδ)
    (centralDualCompact_highest_integral n δ μ hw) hSRV hU
    hRelScalar hIntegrals hSplitImage hord
    G hG hg ξ hξ hrξ gapξ haxis' (hlen.trans (dualWeight_centralRank μ).symm)
    (dualWeight_original_central_normal_form μ hform)

alias sectionFourConclusion := original_sectionFourConclusion

end ClassicalFPP.SectionFour
