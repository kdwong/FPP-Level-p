import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourProposition45DualCharacter
import ClassicalFPP.SectionFourProposition45PlaneRay
import ClassicalFPP.SectionFourCentralCutPlaneBound

/-! The sign deformation for the central datum of Proposition 4.5. -/

noncomputable section
open Langlands.HarishChandra

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open Representation UniversalEnvelopingAlgebra
open MeasureTheory
open AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped TensorProduct ComplexConjugate MonoidAlgebra InnerProductSpace

set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

set_option allowUnsafeReducibility true in
attribute [local reducible] originalNativeCompactWeightData
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option cleanup.letToHave false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

open scoped MovingSignInstances

local notation "v₀" => signDeformationOrigin

attribute [local instance 100] LieRing.ofAssociativeRing

section CentralDatum

variable {r s j b : ℕ} (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
  (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

/-- The two ordinary inducing cases give the same residual-sign
conclusion on the central module of the normal form. -/
theorem moving_sign_ray_of_central_datum
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hj : 0 < j)
    (Y : Representations.{0} (originalSymplecticCartanPair r).pairCoordinates)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hδLowest : (originalNativeCompactWeightData r).IsLowest Y.coaction δ)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (ℓ h : ℝ) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h)
    {start : MovingSignInitialQuotient Y}
    (hCut : CentralMovingSignDatum η hη hlen hform Y ℓ h start) :
    MovingSignRayFrom start δ τ := by
  cases r with
  | zero => omega
  | succ m =>
    by_cases hp : 0 < s
    · unfold CentralMovingSignDatum at hCut
      rw [dif_pos hp] at hCut
      obtain ⟨J, Z, S, ν, hJ, hS, hν, hreal, ⟨R⟩, hq, rfl, hfixed, hplanes, hmove⟩ := hCut
      have hs : 2 * s ≤ m + 1 := by omega
      refine ⟨fun v ↦ centralSignOrdinaryRay hs hp η hη hlen hform J Z ν h v.val,
        fun v ↦ centralSignOppositeOrdinaryRay hs hp η hη hlen hform J Z ν h v.val, ?_⟩
      exact moving_sign_planes_prescribed_quotient
        (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) hs hp η hη hlen hform J hJ Z S hS R ν hν hreal
        hq.1 (Classical.choose hq.2) (Classical.choose_spec hq.2) δ τ hδLowest hδ hτ
        ℓ h hℓ hgap hfixed hplanes hmove
    · have hs : s = 0 := Nat.eq_zero_of_not_pos hp
      subst s
      unfold CentralMovingSignDatum at hCut
      rw [dif_neg (Nat.lt_irrefl 0)] at hCut
      obtain ⟨S, ν, hν, hreal, hq, rfl, hfixed, hmove⟩ := hCut
      have hlen' : m + 1 = j + b := by omega
      have hη₀ (i : Fin (m + 1)) : η i = if i.val < j then 1 else 0 := by
        rw [hform]
        simp only [Nat.zero_add]
        split_ifs <;> omega
      have hδ₀ : (originalNativeCompactWeightData (m + 1)).IsHighestWeight δ
          (originalNativeCompactWeight (m + 1) (fun i ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ))) := by
        simpa only [hη₀] using hδ
      refine ⟨fun v ↦ zeroSignOrdinaryRay S ν h v.val, fun v ↦ zeroSignOppositeOrdinaryRay S ν h v.val, ?_⟩
      exact moving_sign_lines_prescribed_quotient
        (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) hlen' S ν hν hreal
        hq.1 (Classical.choose hq.2) (Classical.choose_spec hq.2) δ τ hδLowest hδ₀ hτ
        ℓ h hℓ hgap hfixed hmove

theorem moving_sign_residual_of_central_datum
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hj : 0 < j)
    (Y : Representations.{0} (originalSymplecticCartanPair r).pairCoordinates)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hδLowest : (originalNativeCompactWeightData r).IsLowest Y.coaction δ)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (ℓ h : ℝ) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h)
    {start : MovingSignInitialQuotient Y}
    (hCut : CentralMovingSignDatum η hη hlen hform Y ℓ h start) : MovingSignResidualSigns Y δ τ :=
  (moving_sign_ray_of_central_datum
    (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) η hη hlen hform hj Y δ τ hδLowest hδ hτ ℓ h hℓ hgap hCut).residualSigns

/-- A real spectral cut and the restored half-content bound suffice on any
Harish-Chandra module, before a particular central factor is selected. -/
theorem moving_sign_hc_ray
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)

    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hδ : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hwt : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (hj : 0 < j) (Λ : Module.Dual ℂ (originalNativeFullCartan r))
    (hΛ : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r η hη).centralCharacter Λ))
    (hΛreal : ∀ k, ((originalNativeFullWeightBasis r).repr Λ k).im = 0)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
    (hgap : ∀ k, |((originalNativeFullWeightBasis r).repr Λ k).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis r).repr Λ k).re|)
    {start : MovingSignInitialQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)}
    (hinit : CentralMovingSignInitialDatum η hη hlen hform Y h23 δ hY hδ hwt Λ h start)
    (hhalf : CentralFineRestoredHalfBound η hη hlen hform Y h23 δ hY hδ hwt ℓ) :
    MovingSignRayFrom start δ τ :=
  moving_sign_ray_of_central_datum
    (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) η hη hlen hform hj (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) δ τ hδ hwt hτ
    ℓ h hℓ hwidth (centralMovingSignDatum_of_spectral_cut η hη hlen hform Y h23 δ hY hδ hwt
      Λ hΛ hΛreal hgap hinit hhalf)

end CentralDatum

section SelectedCentralCut

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hf : signedContent μ ≠ 0) (hc : centralContentValue ∘ signedContent μ ≠ 0)

local notation "c" => centralContentValue ∘ signedContent μ
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "Cf" => originalContentBottomLayerCartan n μ hμ hf
local notation "Cc" => centralContentBottomLayerCartan n μ hμ hc
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
local notation "r" => Finset.card (contentLevelIndexSet c 0)
local notation "η" => centralContentFactorWeight μ
local notation "hη" => centralContentFactorWeight_antitone μ hμ
local notation "cz" => c ∘ Equiv.symm (zeroContentProductAxes c) ∘ Sum.inr
local notation "D₀" => originalNativeCompactWeightData r

variable {X : HC.{0} (splitSymplecticPresentation n).pair}
variable (Zc : ABPTV.CorrespondingLeviDatum (centralContentBottomLayerCartan n μ hμ hc) X
  (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
  (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ)))) (L : CentralContentSelectedFactors μ hμ hc Zc)

local notation "Y" => zeroGradeObject cz (zeroContentProductAxes_zero_grading c) L.W L.W_harishChandra

/-- Restrict the character of the original selected fine Levi in
stages, then apply the half-content estimate of Proposition 4.3 to the
same central module. The fine grading may have no discrete planes. -/
theorem centralFineRestoredHalfBound_of_central_cut
    (h23a : ABPTV.Theorem23Statement P)
    (h23c : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (δa : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hδa : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δa) (hwta : (D).IsHighestWeight δa ωμ)
    (Zf : ABPTV.CorrespondingLeviDatum Cf X ωμ α)
    {s j b : ℕ} (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).IsIrreducible)
    (hδ : (D₀).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).coaction δ)
    (hw : (D₀).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    {ℓ : ℝ} (hlow : ∀ i, |signedContent μ i| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr
        (Zf.parameter + (originalContentParabolic n μ hμ hf).rhoU) i).re| ≤ ℓ) :
    CentralFineRestoredHalfBound η hη hlen hform Y h23c δ hY hδ hw ℓ := by
  intro hp
  let h₀ := central_signedContent_ne_zero s hp η hlen hform
  refine ⟨zeroFactorFullParameter c Zf.parameter, ?_, ?_⟩
  · exact centralCut_selected_fine_character μ hμ h₀ hf hc Zc L
      h23a h23c δa hX hδa hwta Zf δ hY hδ hw
  · exact centralContentFactor_half_restored_bound μ hμ hf h₀ Zf.parameter hlow

set_option maxHeartbeats 650000 in
/-- The reflected bound depends only on the selected central factor and its
lowest type. In particular it is independent of the realization of the
product of the lowest types in the original representation. -/
theorem reflected_half_bound_of_selected_central_factor
    (h23a : ABPTV.Theorem23Statement P)
    (h23c : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (δa : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hδa : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δa) (hwta : (D).IsHighestWeight δa ωμ)
    (Zf : ABPTV.CorrespondingLeviDatum Cf X ωμ α)
    {s j b : ℕ} (hlen : 2 * s + j + b = r)
    (hform : ∀ i, dualWeight η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).IsIrreducible)
    (hδ : (D₀).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).coaction δ)
    (hw : (D₀).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    {ℓ : ℝ} (hlow : ∀ i, |signedContent μ i| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr
        (Zf.parameter + (originalContentParabolic n μ hμ hf).rhoU) i).re| ≤ ℓ) :
    CentralFineRestoredHalfBound (dualWeight η) (dualWeight_antitone η hη) hlen hform
      (centralDualObject r Y) h23c (centralDualCompactType δ)
      (centralDualObject_irreducible r Y hY) (centralDualHC_lowest r Y δ hδ)
      (centralDualCompact_highest_integral r δ η hw) ℓ := by
  refine dual_half_bound_of_selected_character η hη hlen hform Y h23c δ hY hδ hw ℓ ?_
  intro h₀
  exact ⟨zeroFactorFullParameter c Zf.parameter,
    centralCut_selected_fine_character μ hμ h₀ hf hc Zc L
      h23a h23c δa hX hδa hwta Zf δ hY hδ hw,
    centralContentFactor_half_restored_bound μ hμ hf h₀ Zf.parameter hlow⟩

/-- The residual conclusion on the actual central factor, with the
spectral cut supplied in ambient coordinates. The chosen quotient at
zero and its moving sign condition are those in `hinit`. -/
theorem moving_sign_ray_of_selected_central_cut
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (h23a : ABPTV.Theorem23Statement P)
    (h23c : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (δa : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hδa : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δa) (hwta : (D).IsHighestWeight δa ωμ)
    (Zf : ABPTV.CorrespondingLeviDatum Cf X ωμ α)
    {s j b : ℕ} (hj : 0 < j) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).IsIrreducible)
    (hδ : (D₀).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).coaction δ)
    (hw : (D₀).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (hτ : (D₀).IsHighestWeight τ (originalNativeCompactWeight r
      (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hΛ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hΛreal : ∀ i, ((originalNativeFullWeightBasis n).repr Λ i).im = 0)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
    (hgap : ∀ i, |((originalNativeFullWeightBasis n).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis n).repr Λ i).re|)
    (hlow : ∀ i, |signedContent μ i| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr
        (Zf.parameter + (originalContentParabolic n μ hμ hf).rhoU) i).re| ≤ ℓ)
    {start : MovingSignInitialQuotient (Y).obj}
    (hinit : CentralMovingSignInitialDatum η hη hlen hform Y h23c δ hY hδ hw
      (zeroFactorFullParameter c (Zf.parameter + (originalContentParabolic n μ hμ hf).rhoU)) h start) :
    MovingSignRayFrom start δ τ := by
  let ψ := zeroFactorFullParameter c (@Add.add (Module.Dual ℂ (originalNativeFullCartan n))
    inferInstance Zf.parameter (originalContentParabolic n μ hμ hf).rhoU)
  have hspec := centralContentSelectedFactor_real_character_gap μ hμ hf hc
    Zc L δa hX hδa hwta Zf Λ hΛ hΛreal hgap
  have hhalf := centralFineRestoredHalfBound_of_central_cut μ hμ hf hc Zc L h23a h23c
    δa hX hδa hwta Zf hlen hform δ hY hδ hw hlow
  exact moving_sign_hc_ray
    (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) η hη hlen hform Y h23c δ τ hY hδ hw hτ hj ψ hspec.1
    hspec.2.1 hℓ hwidth hspec.2.2 hinit hhalf

end SelectedCentralCut

section NoExterior

variable {m : ℕ}
local notation "r" => m + 1
local notation "P" => originalSymplecticCartanPair r
local notation "D" => originalNativeCompactWeightData r
local notation "A" => compactSymplecticCoordinateAlgebra r
local notation "γ" => originalSymplecticPairConjugation r

/-- If the central factor is the original module, the two detecting
isotypic spaces already lie in its first level. -/
theorem proposition45_moving_sign_without_exterior
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    {K : Type}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    (Y : HC.{0} (splitSymplecticPresentation r).pair) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (H : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).InvariantHermitianForm γ) (hH : H.toForm.Nondegenerate)
    (ε : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hcont : ∀ a, Continuous fun k ↦ (ε k).ofConv a) (hreal : ∀ k, (γ).coordinate.point (ε k) = ε k)
    (h23 : ABPTV.Theorem23Statement P) {s j b : ℕ} (hj : 0 < j)
    (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (δ τ : CompactType A) (hδ : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hwt : (D).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (hτ : (D).IsHighestWeight τ (originalNativeCompactWeight r
      (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan r))
    (hΛ : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r η hη).centralCharacter Λ))
    (hΛreal : ∀ i, ((originalNativeFullWeightBasis r).repr Λ i).im = 0)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
    (hgap : ∀ i, |((originalNativeFullWeightBasis r).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis r).repr Λ i).re|)
    {start : MovingSignInitialQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)}
    (hinit : CentralMovingSignInitialDatum η hη hlen hform Y h23 δ hY hδ hwt Λ h start)
    (hhalf : CentralFineRestoredHalfBound η hη hlen hform Y h23 δ hY hδ hwt ℓ) :
    (D).IsNeighbor δ τ ∧
    MovingSignRayFrom start δ τ ∧
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation r) D Y) := by
  let i : Fin r := ⟨s + j - 1, by omega⟩
  let k : Fin r := ⟨s + j + b - 1, by omega⟩
  have hi : i.val + 1 = s + j := by dsimp [i]; omega
  have hk : k.val + 1 = s + j + b := by dsimp [k]; omega
  have he := signDetectingWeight_loweredPair η hform i k hi hk
  have hs : i < k → η k < η i := by
    intro h
    have hv : i.val < k.val := h
    rw [hform i, hform k]
    split_ifs <;> omega
  have hNeighbor : (D).IsNeighbor δ τ := by
    apply sign_ambient_loweredPair_neighbor δ τ η hη i k (by change i.val ≤ k.val; omega) hs
    · rw [he]
      exact signDetectingWeight_antitone s j b
    · exact hwt
    · rwa [he]
  have hRay := moving_sign_hc_ray
    (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) η hη hlen hform Y h23 δ τ hY hδ hwt hτ hj
    Λ hΛ hΛreal hℓ hwidth hgap hinit hhalf
  refine ⟨hNeighbor, hRay, ?_⟩
  obtain ⟨G, _, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hRay.residualSigns
  have hGne : G.toForm ≠ 0 := by
    intro hz
    simp [hz] at hu
  have hHne : H.toForm ≠ 0 := by
    intro hz
    letI : Nontrivial Y.obj.V := hY.1
    obtain ⟨w, hw⟩ := exists_ne (0 : Y.obj.V)
    exact hw (hH.1 w (by simp [hz]))
  obtain ⟨a, ha, hscale⟩ := Representations.InvariantHermitianForm.pair_exists_nonzero_real_scalar
    ε hsep hreal G H hcont hY (ABPTV.admissible (splitSymplecticPresentation r) Y) hGne hHne
  refine SectionThree.indefiniteOn_of_scaled_witnesses G.toForm H.toForm LinearMap.id _ a ha
    (u : Y.obj.V) (v : Y.obj.V) (ABPTV.isotypic_le_firstLevel (splitSymplecticPresentation r) Y D hδ (Or.inl rfl) u.property)
    (ABPTV.isotypic_le_firstLevel (splitSymplecticPresentation r) Y D hδ (Or.inr hNeighbor) v.property) hu hv ?_ ?_
  · simp [hscale, Complex.mul_re]
  · simp [hscale, Complex.mul_re]

end NoExterior


end ClassicalFPP.SectionFour
