import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourProposition45CentralDatum
import ClassicalFPP.SectionFourMovingLine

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

local notation "v₀" => signDeformationOrigin

attribute [local instance 100] LieRing.ofAssociativeRing

section Cut

set_option Elab.async false
set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4096
set_option allowUnsafeReducibility true in
attribute [local reducible] originalNativeCompactWeightData
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable {r s j b : ℕ} (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

set_option maxHeartbeats 3000000 in
/-- The normalized mixed ordinary quotient can be chosen with a line
above the cut before testing the signs of its lines. -/
theorem centralMovingSignInitialDatum_of_srv_planes_at_cut
    (hp : 0 < s) (hs : 2 * s ≤ r)
    (hSRV : (centralOriginalInductionGeometry s hs hp η hη hlen hform).RealLanglandsRealizationStatement)
    (hclass : ∀ J : OrdinaryInduction.SRV.InductionGeometry
      (centralOriginalCartanGeometry s hs hp η hη hlen hform)
      (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
      (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η),
      OrdinaryInduction.SRV.InductionGeometry.LinearDiscreteSeriesClassificationStatement
        (O₀ := centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
        (fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q}) J)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hδ : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hwt : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan r))
    (hΛ : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r η hη).centralCharacter Λ))
    (hΛreal : ∀ i, ((originalNativeFullWeightBasis r).repr Λ i).im = 0)
    {ℓ h : ℝ} (hwidth : ℓ < h)
    (hhalf : CentralFineRestoredHalfBound η hη hlen hform Y h23 δ hY hδ hwt ℓ)
    (hhigh : ∃ k, h ≤ |((originalNativeFullWeightBasis r).repr Λ k).re|) :
    let G := centralOriginalCartanGeometry s hs hp η hη hlen hform
    ∃ (J : OrdinaryInduction.SRV.InductionGeometry G
        (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
        (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η))
      (Z : Representations.{0} J.leviPair)
      (S : Finset (centralOrdinaryLineIndices (n := r) s)) (ν : Module.Dual ℂ G.splitSpace),
      (centralOriginalInductionGeometry s hs hp η hη hlen hform).SameCompactRestrictions J ∧
      J.IsDominant ν ∧ S.card = j ∧
      (∀ (x : G.splitSpace) (x₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ),
        x.val.val = (1 : ℂ) ⊗ₜ[ℝ] x₀ → (ν x).im = 0) ∧
      (∀ k, 0 ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν k) ∧
      Nonempty (OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
        (OrdinaryInduction.LinearLeviCoordinates.plane
          (fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q})
          (centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform)
          (centralLinearLeviCoordinates s hs hp η hη hlen hform))
        (centralLinearLeviCoordinates s hs hp η hη hlen hform).compact
        (centralOrdinarySubsetSign s hs S)) ∧
      (∃ i : centralOrdinaryLineIndices (n := r) s,
        h ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val) ∧
      ∃ hq : OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) (J.data.ordinaryFrom Z ν),
        (∃ k ∈ centralSignRayLines hs hp η hη hlen hform ν h, k ∈ S) →
        CentralMovingSignInitialDatum η hη hlen hform Y h23 δ hY hδ hwt Λ h
          (MovingSignInitialQuotient.ofPrescribed hq) := by
  have hInductionData :=
    centralPlaneInducingDatum_and_fineLevi_of_srv s hs hp η hη hlen hform h23 hSRV hclass
      Y δ hY hδ hwt Λ hΛ hΛreal
  obtain ⟨J, hJ, Z, S, ν, hcard, hdom, hreal, hplanes, hq, hzero, γ, hγ, _, f, hf⟩ := hInductionData
  have hGrading := centralOrdinaryGrading_exists_realSplit hs hp η hη hlen hform J
  obtain ⟨x, hx⟩ := hGrading
  obtain ⟨R⟩ := hplanes
  obtain ⟨hY', q, hq'⟩ := hq
  let F := centralOrdinaryQuarterTurns_flagConjugacy hs hp η hη hlen hform J x hx hJ
  let ν' := F.parameter ν
  have ht := centralOrdinaryQuarterTurns_prescribed hs hp η hη hlen hform
    J x hx hJ Z S R γ ν hγ hzero
  change QuarterTurnQuotients F Z γ ν at ht
  unfold QuarterTurnQuotients at ht
  have hQR := ht q f hq' hf
  obtain ⟨_, _, q', f', _, _, hsurj', hf'⟩ := hQR
  have hdom' : F.geometry.IsDominant ν' :=
    centralOrdinaryQuarterTurns_dominant hs hp η hη hlen hform J x hx hJ ν hdom
  have hreal' := centralOrdinaryQuarterTurns_parameter_real hs hp η hη hlen hform J x hx hJ ν hreal
  have hexp (i : Fin (r - s)) :
      centralOrdinaryFactorExponent hs hp η hη hlen hform ν' i =
        |centralOrdinaryFactorExponent hs hp η hη hlen hform ν i| := by
    refine Eq.trans ?_ (centralOrdinaryPositiveParameter_exponent hs hp η hη hlen hform J ν hdom x hx i)
    exact congrArg (fun z : ℂ ↦ z.re / (if i.val < s then 2 else 1 : ℝ))
      (centralOrdinaryQuarterTurns_parameter_coordinate hs hp η hη hlen hform J x hx hJ ν i)
  have hnonneg (i : Fin (r - s)) := (hexp i).trans_ge (abs_nonneg _)
  have hJ' : (centralOriginalInductionGeometry s hs hp η hη hlen hform).SameCompactRestrictions
      F.geometry := by
    have he := F.geometry_sameCompactRestrictions
    unfold OrdinaryInduction.SRV.InductionGeometry.SameCompactRestrictions at hJ he ⊢
    exact ⟨he.1.trans hJ.1, he.2.1.trans hJ.2.1, he.2.2.1.trans hJ.2.2.1,
      he.2.2.2.1.trans hJ.2.2.2.1, he.2.2.2.2.trans hJ.2.2.2.2⟩
  have hpres : OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
      (F.geometry.data.ordinaryFrom Z ν') := ⟨hY', q', hsurj'⟩

  let B := originalContentBottomLayerInput r η hη
    (central_signedContent_ne_zero s hp η hlen hform) Y δ hY hδ hwt
  let M := (B.selectedLevi h23).inducing
  obtain ⟨ψ, hψ, hlow⟩ := hhalf hp
  let : Nontrivial M.V := (B.selectedLevi h23).irreducible.1
  obtain ⟨w, hw⟩ := exists_ne (0 : M.V)
  have hp' := centralFineLevi_plane_bound_of_half_content hs hp η hη hlen hform
    F.geometry γ hγ ν' M w hw f' hf' ψ hψ ℓ hlow
  have hb (i : Fin (r - s)) (hi : i.val < s) :
      |centralOrdinaryFactorExponent hs hp η hη hlen hform ν' i| + 1 / 2 ≤ ℓ := by
    simpa only [centralOrdinaryFactorExponent, if_pos hi] using hp' i hi
  let : Nontrivial (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).V := hY'.1
  obtain ⟨v, hv⟩ := exists_ne (0 : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).V)
  have hm := centralOrdinaryPlaneQuotient_exists_high_line hs hp η hη hlen hform
    F.geometry R ν' q' hsurj' v hv Λ hΛ hΛreal hwidth hnonneg hb hhigh
  refine ⟨F.geometry, Z, S, ν', hJ', hdom', hcard, hreal', hnonneg, ⟨R⟩, hm, hpres, fun hmove ↦ ?_⟩
  unfold CentralMovingSignInitialDatum
  rw [dif_pos hp]
  exact ⟨F.geometry, Z, S, ν', hJ', hcard, hdom', hreal', ⟨R⟩, hpres, rfl, hnonneg, hmove, γ, hγ, f', hf'⟩

/-- An ordinary quotient with a moving line, chosen before asking
whether any of its moving lines is a sign line. -/
def CentralMovingSignChoiceAtCut

    (Y : HC.{0} (splitSymplecticPresentation r).pair) (ℓ h : ℝ)
    (conclusion : MovingSignInitialQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) → Prop) : Prop :=
  if hp : 0 < s then
    let hs : 2 * s ≤ r := by omega
    let G := centralOriginalCartanGeometry s hs hp η hη hlen hform
    ∃ (J : OrdinaryInduction.SRV.InductionGeometry G
        (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
        (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η))
      (Z : Representations.{0} J.leviPair)
      (S : Finset (centralOrdinaryLineIndices (n := r) s)) (ν : Module.Dual ℂ G.splitSpace),
      (centralOriginalInductionGeometry s hs hp η hη hlen hform).SameCompactRestrictions J ∧
      J.IsDominant ν ∧ S.card = j ∧
      (∀ (x : G.splitSpace) (x₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ),
        x.val.val = (1 : ℂ) ⊗ₜ[ℝ] x₀ → (ν x).im = 0) ∧
      (∀ k, 0 ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν k) ∧
      Nonempty (OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
        (OrdinaryInduction.LinearLeviCoordinates.plane
          (fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q})
          (centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform)
          (centralLinearLeviCoordinates s hs hp η hη hlen hform))
        (centralLinearLeviCoordinates s hs hp η hη hlen hform).compact
        (centralOrdinarySubsetSign s hs S)) ∧
      (∀ i : centralOrdinaryLineIndices (n := r) s,
        let x := centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val
        0 ≤ x ∧ (x ≤ ℓ ∨ h ≤ x)) ∧
      (∃ i : centralOrdinaryLineIndices (n := r) s,
        h ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val) ∧
      ∃ hq : OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) (J.data.ordinaryFrom Z ν),
        (∃ k ∈ centralSignRayLines hs hp η hη hlen hform ν h, k ∈ S) →
          conclusion (MovingSignInitialQuotient.ofPrescribed hq)
  else
    ∃ (S : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ (Fin r → ℂ)),
      OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν ∧
      (∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) ∧
      (∀ i, let x := (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
            0 ≤ x ∧ (x ≤ ℓ ∨ h ≤ x)) ∧
      (∃ i, h ≤ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re) ∧
      ∃ hq : OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
        ((originalZeroFinePrincipalData r).principal (centralSubsetSignModule S.val) ν),
        (∃ i ∈ zeroSignRayLines ν h, i ∈ S.val) → conclusion (MovingSignInitialQuotient.ofPrescribed hq)

theorem centralMovingSignChoice_at_cut_of_classification
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hδ : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hwt : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan r))
    (hΛ : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r η hη).centralCharacter Λ))
    (hΛreal : ∀ i, ((originalNativeFullWeightBasis r).repr Λ i).im = 0)
    {ℓ h : ℝ} (hwidth : ℓ < h)
    (hhalf : CentralFineRestoredHalfBound η hη hlen hform Y h23 δ hY hδ hwt ℓ)
    (hgap : ∀ i, |((originalNativeFullWeightBasis r).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis r).repr Λ i).re|)
    (hhigh : ∃ i, h ≤ |((originalNativeFullWeightBasis r).repr Λ i).re|)
    (conclusion : MovingSignInitialQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) → Prop)
    (detect : ∀ start, CentralMovingSignInitialDatum η hη hlen hform Y h23 δ hY hδ hwt Λ h start →
      conclusion start) :
    CentralMovingSignChoiceAtCut η hη hlen hform Y ℓ h conclusion := by
  unfold CentralMovingSignChoiceAtCut
  by_cases hp : 0 < s
  · rw [dif_pos hp]
    have hs : 2 * s ≤ r := by omega
    obtain ⟨J, Z, S, ν, hJ, hdom, hcard, hreal, hn, hR, hmv, hq, hd⟩ :=
      centralMovingSignInitialDatum_of_srv_planes_at_cut η hη hlen hform hp hs
        (hSRV.real r s j b hs hp η hη hlen hform) (hSRV.discrete r s j b hs hp η hη hlen hform)
        Y h23 δ hY hδ hwt Λ hΛ hΛreal hwidth hhalf hhigh
    refine ⟨J, Z, S, ν, hJ, hdom, hcard, hreal, hn, hR, ?_, hmv, hq, fun hmove ↦ detect _ (hd hmove)⟩
    intro i
    refine ⟨hn i.val, ?_⟩
    let W := ABPTV.inCoordinates (splitSymplecticPresentation r) Y
    letI : Nontrivial W.V := hY.1
    obtain ⟨v,hv⟩ := exists_ne (0 : W.V)
    obtain ⟨R⟩ := hR
    obtain ⟨q,hq'⟩ := hq.2
    have hg := centralOrdinaryPlaneQuotient_line_gap hs hp η hη hlen hform J R ν q hq'
      v hv Λ hΛ hΛreal hgap i
    rw [abs_of_nonneg (hn i.val)] at hg
    exact hg
  · rw [dif_neg hp]
    have hline (i : Fin r) : η i = if i.val < j then 1 else 0 := by
      rw [hform]
      split_ifs <;> omega
    obtain ⟨S, ν, hdom, hreal, hspec, hq⟩ := centralZero_exists_prescribed_sign_quotient
      (by omega : j ≤ r) (hSRV.zero r) Y η hη hline δ hY hδ hwt Λ hΛ hΛreal
    refine ⟨S, ν, hdom, hreal, ?_, exists_high_ordinary_line_of_split_spectrum Λ ν hspec hhigh,
      hq, fun hmove ↦ detect _ ?_⟩
    · intro i
      have hi : (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re ∈
          coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) Λ := by
        rw [hspec]
        exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
      obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hi
      dsimp only
      rw [← hk]
      exact ⟨abs_nonneg _, hgap k⟩
    unfold CentralMovingSignInitialDatum
    rw [dif_neg hp]
    exact ⟨S, ν, hdom, hreal, hq, rfl, hspec, hmove⟩

end Cut
end ClassicalFPP.SectionFour
