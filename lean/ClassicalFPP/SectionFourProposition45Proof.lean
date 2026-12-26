import ClassicalFPP.SectionFourLemma44Theorem
import ClassicalFPP.SectionFourProposition45CentralDatum
import ClassicalFPP.SectionFourProposition45PlaneRay
import ClassicalFPP.SectionFourProposition45LineRay
import ClassicalFPP.SectionFourCentralOrdinaryNormalizedFlag
import ClassicalFPP.SectionFourOrdinaryPlaneChamberCharacter
import ClassicalFPP.SectionFourCentralCutPlaneBound
import ClassicalFPP.SectionFourCentralCutSignTransfer
import ClassicalFPP.SectionFourCentralDualSpectrum
import ClassicalFPP.SectionFourCentralDualLeviCharacter
import ClassicalFPP.SectionFourCentralDualCompactPacket
import ClassicalFPP.SectionFourProposition43Theorem
/-! Proposition 4.5 for the bounded central datum.
The proof follows `docs/knowledge/proposition45-proof-draft.md` and
uses the stated algebraic Knapp--Stein and positive Langlands inputs. -/

noncomputable section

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

/-- A real infinitesimal character of a Harish-Chandra module gives a
real character of its dual with the same absolute spectrum. -/
private theorem centralDualHC_real_parameter {r : ℕ} (η : Fin r → ℤ) (hη : Antitone η)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (Y : HarishChandraAction (originalSymplecticCartanPair r) V)
    (ψ : Module.Dual ℂ (originalNativeFullCartan r))
    (hψ : Y.HasInfinitesimalCharacter ((originalLowestPositiveCartan r η hη).centralCharacter ψ))
    (hreal : ∀ i, ((originalNativeFullWeightBasis r).repr ψ i).im = 0) :
    ∃ χ : Module.Dual ℂ (originalNativeFullCartan r),
      (centralDualHarishChandraAction r Y).HasInfinitesimalCharacter
        ((originalLowestPositiveCartan r (dualWeight η) (dualWeight_antitone η hη)).centralCharacter χ) ∧
      (∀ i, ((originalNativeFullWeightBasis r).repr χ i).im = 0) ∧
      coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) χ =
        coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) ψ := by
  let C := originalLowestPositiveCartan r η hη
  let C' := originalLowestPositiveCartan r (dualWeight η) (dualWeight_antitone η hη)
  exact centralDual_nativeSpectrum r Y.toGKModule
    C.positiveElement C'.positiveElement C.regular C'.regular ψ hψ hreal

/-- The Weyl orbit of the reflected parameter has the same multiset of
absolute coordinates. Thus reflection preserves the prescribed spectral gap. -/
private lemma centralDual_preserves_real_gap {r : ℕ} (η : Fin r → ℤ) (hη : Antitone η)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (Y : HarishChandraAction (originalSymplecticCartanPair r) V) (hY : Y.IsIrreducible)
    (ψ : Module.Dual ℂ (originalNativeFullCartan r))
    (hψ : Y.HasInfinitesimalCharacter ((originalLowestPositiveCartan r η hη).centralCharacter ψ))
    (hreal : ∀ i, ((originalNativeFullWeightBasis r).repr ψ i).im = 0)
    {ℓ h : ℝ} (hgap : ∀ i, |((originalNativeFullWeightBasis r).repr ψ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis r).repr ψ i).re|)
    (φ : Module.Dual ℂ (originalNativeFullCartan r))
    (hφ : (centralDualHarishChandraAction r Y).HasInfinitesimalCharacter
      ((originalLowestPositiveCartan r (dualWeight η) (dualWeight_antitone η hη)).centralCharacter φ)) :
    (∀ i, ((originalNativeFullWeightBasis r).repr φ i).im = 0) ∧
    (∀ i, |((originalNativeFullWeightBasis r).repr φ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis r).repr φ i).re|) := by
  let C' := originalLowestPositiveCartan r (dualWeight η) (dualWeight_antitone η hη)
  have hd := centralDualHC_real_parameter η hη Y ψ hψ hreal
  obtain ⟨χ, hχ, hr, hs⟩ := hd
  let : Nontrivial V := hY.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have he : C'.centralCharacter φ = C'.centralCharacter χ :=
    AlgHom.ext fun z ↦ smul_left_injective ℂ hv ((hφ z v).symm.trans (hχ z v))
  have hf := originalNative_centralCharacter_real_absoluteSpectrum r (dualWeight η)
    (dualWeight_antitone η hη) φ χ he hr
  refine ⟨hf.1, fun i ↦ ?_⟩
  have hm : |((originalNativeFullWeightBasis r).repr φ i).re| ∈
      coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) φ :=
    Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  rw [hf.2, hs] at hm
  unfold coordinateAbsoluteRealSpectrum at hm
  obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hm
  rw [← hk]
  exact hgap k

/-- Lowest types pass to the dual Harish-Chandra module with its given
compact action. This comparison is independent of the realization of the module. -/
private theorem centralDualHC_lowest (t : ℕ) {W : Type} [AddCommGroup W] [Module ℂ W]
    (M : HarishChandraAction (originalSymplecticCartanPair t) W)
    (κ : CompactType (compactSymplecticCoordinateAlgebra t))
    (hκ : (originalNativeCompactWeightData t).IsLowest M.compactAction κ) :
    (originalNativeCompactWeightData t).IsLowest (centralDualHarishChandraAction t M).compactAction
      (centralDualCompactType κ) :=
  centralDualCompact_lowest t M.compactAction κ hκ

set_option maxHeartbeats 900000 in
/-- Transfer the restored half-content estimate to the dual selected Levi.
The parameter and its estimate refer to the same original inducing module. -/
private theorem dual_half_bound_of_selected_character
    {r s j b : ℕ} (η : Fin r → ℤ) (hη : Antitone η)
    (hlen : 2 * s + j + b = r)
    (hform : ∀ i, dualWeight η i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (Y : HarishChandraAction (originalSymplecticCartanPair r) V)
    (h23 : Theorem23Statement (originalSymplecticCartanPair r))
    (h23p : Theorem23PacketStagesStatement (originalSymplecticCartanPair r))
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : Y.IsIrreducible)
    (hδ : (originalNativeCompactWeightData r).IsLowest Y.compactAction δ)
    (hwt : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ)))) (ℓ : ℝ)
    (hsource : ∀ hf : signedContent η ≠ 0,
      let Q := originalContentParabolic r η hη hf
      let I := originalContentBottomLayerInput r η hη hf Y δ hY hδ hwt
      ∃ ξ : Module.Dual ℂ (originalNativeFullCartan r),
        Q.HasLeviInfinitesimalCharacter (I.selectedLevi h23).inducing ξ ∧
        ∀ i, |signedContent η i| = 1 / 2 →
          |((originalNativeFullWeightBasis r).repr
            (ξ + (show Module.Dual ℂ (originalNativeFullCartan r) from Q.rhoU)) i).re| ≤ ℓ) :
    CentralFineRestoredHalfBound (dualWeight η) (dualWeight_antitone η hη) hlen hform
      (centralDualHarishChandraAction r Y) h23 (centralDualCompactType δ)
      (centralDualHarishChandraAction_irreducible r Y hY) (centralDualHC_lowest r Y δ hδ)
      (centralDualCompact_highest_integral r δ η hwt) ℓ := by
  intro hp
  let hf' := central_signedContent_ne_zero s hp (dualWeight η) hlen hform
  have hf : signedContent η ≠ 0 := by
    intro hz
    apply hf'
    funext i
    change signedContent (dualWeight η) i = 0
    rw [dualWeight_signedContent, show signedContent η i.rev = 0 from congrFun hz i.rev, neg_zero]
  obtain ⟨ξ, hχ, hlow⟩ := hsource hf
  let Z := (originalContentBottomLayerInput r η hη hf Y δ hY hδ hwt).selectedLevi h23
  obtain ⟨ch⟩ := centralDualFineChamber_exists r η hη hf hf'
  exact centralDualFine_selected_half_bound r η hη hf hf' h23 h23p Y δ hY hδ hwt ξ ℓ hlow
    (centralDualFine_compactPacket r η hη hf hf' Y Z)
    (centralDualFine_restored_character r η hη hf hf' ch Z.inducing ξ hχ)

section CentralDatum

variable {r s j b : ℕ} (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
  (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

/-- The two ordinary inducing cases give the same residual-sign
conclusion on the central module of the normal form. -/
theorem moving_sign_ray_of_central_datum (hj : 0 < j)
    (Y : GKModule.{0} (originalSymplecticCartanPair r).pairCoordinates)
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
      exact moving_sign_planes_prescribed_quotient hs hp η hη hlen hform J hJ Z S hS R ν hν hreal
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
      exact moving_sign_lines_prescribed_quotient hlen' S ν hν hreal
        hq.1 (Classical.choose hq.2) (Classical.choose_spec hq.2) δ τ hδLowest hδ₀ hτ
        ℓ h hℓ hgap hfixed hmove

theorem moving_sign_residual_of_central_datum (hj : 0 < j)
    (Y : GKModule.{0} (originalSymplecticCartanPair r).pairCoordinates)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hδLowest : (originalNativeCompactWeightData r).IsLowest Y.coaction δ)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (ℓ h : ℝ) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h)
    {start : MovingSignInitialQuotient Y}
    (hCut : CentralMovingSignDatum η hη hlen hform Y ℓ h start) : MovingSignResidualSigns Y δ τ :=
  (moving_sign_ray_of_central_datum η hη hlen hform hj Y δ τ hδLowest hδ hτ ℓ h hℓ hgap hCut).residualSigns

/-- A real spectral cut and the restored half-content bound suffice on any
Harish-Chandra module, before a particular central factor is selected. -/
private theorem moving_sign_hc_ray
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (Y : HarishChandraAction (originalSymplecticCartanPair r) W)
    (h23 : Theorem23Statement (originalSymplecticCartanPair r))
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : Y.IsIrreducible)
    (hδ : (originalNativeCompactWeightData r).IsLowest Y.compactAction δ)
    (hwt : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (hj : 0 < j) (Λ : Module.Dual ℂ (originalNativeFullCartan r))
    (hΛ : Y.HasInfinitesimalCharacter ((originalLowestPositiveCartan r η hη).centralCharacter Λ))
    (hΛreal : ∀ k, ((originalNativeFullWeightBasis r).repr Λ k).im = 0)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
    (hgap : ∀ k, |((originalNativeFullWeightBasis r).repr Λ k).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis r).repr Λ k).re|)
    {start : MovingSignInitialQuotient Y.toGKModule}
    (hinit : CentralMovingSignInitialDatum η hη hlen hform Y h23 δ hY hδ hwt Λ h start)
    (hhalf : CentralFineRestoredHalfBound η hη hlen hform Y h23 δ hY hδ hwt ℓ) :
    MovingSignRayFrom start δ τ :=
  moving_sign_ray_of_central_datum η hη hlen hform hj Y.toGKModule δ τ hδ hwt hτ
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

variable {V : Type} [AddCommGroup V] [Module ℂ V] {X : HarishChandraAction (originalSymplecticCartanPair n) V}
variable (Zc : CorrespondingLeviDatum (centralContentBottomLayerCartan n μ hμ hc) X
  (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
  (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ)))) (L : CentralContentSelectedFactors μ hμ hc Zc)

local notation "Y" => zeroGradeHarishChandraAction cz (zeroContentProductAxes_zero_grading c) L.W L.W_harishChandra

/-- Restrict the character of the original selected fine Levi in
stages, then apply the half-content estimate of Proposition 4.3 to the
same central module. The fine grading may have no discrete planes. -/
theorem centralFineRestoredHalfBound_of_central_cut
    (h23a : Theorem23Statement P) (h23p : Theorem23PacketStagesStatement P)
    (h23c : Theorem23Statement (originalSymplecticCartanPair r))
    (δa : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : X.IsIrreducible)
    (hδa : (D).IsLowest X.compactAction δa) (hwta : (D).IsHighestWeight δa ωμ)
    (Zf : CorrespondingLeviDatum Cf X ωμ α)
    {s j b : ℕ} (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (Y).IsIrreducible)
    (hδ : (D₀).IsLowest (Y).compactAction δ)
    (hw : (D₀).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    {ℓ : ℝ} (hlow : ∀ i, |signedContent μ i| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr
        (Zf.parameter + (originalContentParabolic n μ hμ hf).rhoU) i).re| ≤ ℓ) :
    CentralFineRestoredHalfBound η hη hlen hform Y h23c δ hY hδ hw ℓ := by
  intro hp
  let h₀ := central_signedContent_ne_zero s hp η hlen hform
  refine ⟨zeroFactorFullParameter c Zf.parameter, ?_, ?_⟩
  · exact centralCut_selected_fine_character μ hμ h₀ hf hc Zc L
      h23a h23p h23c δa hX hδa hwta Zf δ hY hδ hw
  · exact centralContentFactor_half_restored_bound μ hμ hf h₀ Zf.parameter hlow

set_option maxHeartbeats 650000 in
/-- The reflected bound depends only on the selected central factor and its
lowest type. In particular it is independent of the realization of the
product of the lowest types in the original representation. -/
private theorem reflected_half_bound_of_selected_central_factor
    (h23a : Theorem23Statement P) (h23p : Theorem23PacketStagesStatement P)
    (h23c : Theorem23Statement (originalSymplecticCartanPair r))
    (h23cp : Theorem23PacketStagesStatement (originalSymplecticCartanPair r))
    (δa : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : X.IsIrreducible)
    (hδa : (D).IsLowest X.compactAction δa) (hwta : (D).IsHighestWeight δa ωμ)
    (Zf : CorrespondingLeviDatum Cf X ωμ α)
    {s j b : ℕ} (hlen : 2 * s + j + b = r)
    (hform : ∀ i, dualWeight η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (Y).IsIrreducible)
    (hδ : (D₀).IsLowest (Y).compactAction δ)
    (hw : (D₀).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    {ℓ : ℝ} (hlow : ∀ i, |signedContent μ i| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr
        (Zf.parameter + (originalContentParabolic n μ hμ hf).rhoU) i).re| ≤ ℓ) :
    CentralFineRestoredHalfBound (dualWeight η) (dualWeight_antitone η hη) hlen hform
      (centralDualHarishChandraAction r Y) h23c (centralDualCompactType δ)
      (centralDualHarishChandraAction_irreducible r Y hY) (centralDualHC_lowest r Y δ hδ)
      (centralDualCompact_highest_integral r δ η hw) ℓ := by
  refine dual_half_bound_of_selected_character η hη hlen hform Y h23c h23cp δ hY hδ hw ℓ ?_
  intro h₀
  exact ⟨zeroFactorFullParameter c Zf.parameter,
    centralCut_selected_fine_character μ hμ h₀ hf hc Zc L
      h23a h23p h23c δa hX hδa hwta Zf δ hY hδ hw,
    centralContentFactor_half_restored_bound μ hμ hf h₀ Zf.parameter hlow⟩

/-- The residual conclusion on the actual central factor, with the
spectral cut supplied in ambient coordinates. The chosen quotient at
zero and its moving sign condition are those in `hinit`. -/
theorem moving_sign_ray_of_selected_central_cut
    (h23a : Theorem23Statement P) (h23p : Theorem23PacketStagesStatement P)
    (h23c : Theorem23Statement (originalSymplecticCartanPair r))
    (δa : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : X.IsIrreducible)
    (hδa : (D).IsLowest X.compactAction δa) (hwta : (D).IsHighestWeight δa ωμ)
    (Zf : CorrespondingLeviDatum Cf X ωμ α)
    {s j b : ℕ} (hj : 0 < j) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (Y).IsIrreducible)
    (hδ : (D₀).IsLowest (Y).compactAction δ)
    (hw : (D₀).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (hτ : (D₀).IsHighestWeight τ (originalNativeCompactWeight r
      (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hΛ : X.HasInfinitesimalCharacter ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hΛreal : ∀ i, ((originalNativeFullWeightBasis n).repr Λ i).im = 0)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
    (hgap : ∀ i, |((originalNativeFullWeightBasis n).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis n).repr Λ i).re|)
    (hlow : ∀ i, |signedContent μ i| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr
        (Zf.parameter + (originalContentParabolic n μ hμ hf).rhoU) i).re| ≤ ℓ)
    {start : MovingSignInitialQuotient (Y).toGKModule}
    (hinit : CentralMovingSignInitialDatum η hη hlen hform Y h23c δ hY hδ hw
      (zeroFactorFullParameter c (Zf.parameter + (originalContentParabolic n μ hμ hf).rhoU)) h start) :
    MovingSignRayFrom start δ τ := by
  let ψ := zeroFactorFullParameter c (@Add.add (Module.Dual ℂ (originalNativeFullCartan n))
    inferInstance Zf.parameter (originalContentParabolic n μ hμ hf).rhoU)
  have hspec := centralContentSelectedFactor_real_character_gap μ hμ hf hc
    Zc L h23p δa hX hδa hwta Zf Λ hΛ hΛreal hgap
  have hhalf := centralFineRestoredHalfBound_of_central_cut μ hμ hf hc Zc L h23a h23p h23c
    δa hX hδa hwta Zf hlen hform δ hY hδ hw hlow
  exact moving_sign_hc_ray η hη hlen hform Y h23c δ τ hY hδ hw hτ hj ψ hspec.1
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
    {V K : Type} [AddCommGroup V] [Module ℂ V]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    (Y : HarishChandraAction P V) (hY : Y.IsIrreducible)
    (H : Y.toGKModule.InvariantHermitianForm γ) (hH : H.toForm.Nondegenerate)
    (ε : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hcont : ∀ a, Continuous fun k ↦ (ε k).ofConv a) (hreal : ∀ k, (γ).coordinate.point (ε k) = ε k)
    (h23 : Theorem23Statement P) {s j b : ℕ} (hj : 0 < j)
    (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (δ τ : CompactType A) (hδ : (D).IsLowest Y.compactAction δ)
    (hwt : (D).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (hτ : (D).IsHighestWeight τ (originalNativeCompactWeight r
      (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan r))
    (hΛ : Y.HasInfinitesimalCharacter ((originalLowestPositiveCartan r η hη).centralCharacter Λ))
    (hΛreal : ∀ i, ((originalNativeFullWeightBasis r).repr Λ i).im = 0)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
    (hgap : ∀ i, |((originalNativeFullWeightBasis r).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis r).repr Λ i).re|)
    {start : MovingSignInitialQuotient Y.toGKModule}
    (hinit : CentralMovingSignInitialDatum η hη hlen hform Y h23 δ hY hδ hwt Λ h start)
    (hhalf : CentralFineRestoredHalfBound η hη hlen hform Y h23 δ hY hδ hwt ℓ) :
    (D).IsNeighbor δ τ ∧
    MovingSignRayFrom start δ τ ∧
    IndefiniteOn H.toForm (Y.firstNoncompactLevel D) := by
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
  have hRay := moving_sign_hc_ray η hη hlen hform Y h23 δ τ hY hδ hwt hτ hj
    Λ hΛ hΛreal hℓ hwidth hgap hinit hhalf
  refine ⟨hNeighbor, hRay, ?_⟩
  obtain ⟨G, _, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hRay.residualSigns
  have hGne : G.toForm ≠ 0 := by
    intro hz
    simp [hz] at hu
  have hHne : H.toForm ≠ 0 := by
    intro hz
    letI : Nontrivial V := hY.1
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    exact hw (hH.1 w (by simp [hz]))
  obtain ⟨a, ha, hscale⟩ := GKModule.InvariantHermitianForm.pair_exists_nonzero_real_scalar
    ε hsep hreal G H hcont hY Y.admissible hGne hHne
  refine SectionThree.indefiniteOn_of_scaled_witnesses G.toForm H.toForm LinearMap.id _ a ha
    (u : V) (v : V) (Y.isotypic_le_firstNoncompactLevel D hδ (Or.inl rfl) u.property)
    (Y.isotypic_le_firstNoncompactLevel D hδ (Or.inr hNeighbor) v.property) hu hv ?_ ?_
  · simp [hscale, Complex.mul_re]
  · simp [hscale, Complex.mul_re]

end NoExterior

section Transfer
open SectionThree
variable {m : ℕ}
local notation "P₀" => originalSymplecticCartanPair (m + 1)
local notation "D₀" => originalNativeCompactWeightData (m + 1)
local notation "ω" => originalNativeCompactWeight (m + 1)
set_option maxHeartbeats 1000000 in
/-- The last step of Proposition 4.5. The ambient occurrence is the one
obtained from `moving_sign_ambient_of_lemma44`, and the residual signs are
the conclusion of the appropriate ordinary ray above. -/
theorem moving_sign_ambient_of_residual_witness
    {B V A₂ g₂ K₁ K₂ : Type} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
    [CommRing A₂] [HopfAlgebra ℝ A₂] [LieRing g₂] [LieAlgebra ℂ g₂]
    [Group K₁] [TopologicalSpace K₁] [IsTopologicalGroup K₁] [T2Space K₁] [CompactSpace K₁]
    [MeasurableSpace K₁] [BorelSpace K₁]
    [Group K₂] [TopologicalSpace K₂] [IsTopologicalGroup K₂] [T2Space K₂] [CompactSpace K₂]
    [MeasurableSpace K₂] [BorelSpace K₂]
    {P₂ : PairCoordinates (ℂ ⊗[ℝ] A₂) g₂} {γ₂ : PairConjugation P₂}
    {Q : ProperThetaStableParabolic (P₀) B} {C : BottomLayerCartan (D₀) Q}
    {X : HarishChandraAction (P₀) V} (I : BottomLayerInput C X) (h23 : Theorem23Statement (P₀))
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (b : (I.selectedLevi h23).LeviForm) (hb : b.toForm.Nondegenerate)
    (μ : Fin (m + 1) → ℤ) (hμ : I.weight = ω (fun i ↦ (μ i : ℂ)))
    {η τ₀ : Fin (centralRank μ) → ℤ} (hAmbient : SignAmbientOccurrence μ η τ₀)
    (Y : GKModule.{0} (originalSymplecticCartanPair (centralRank μ)).pairCoordinates)
    (W : GKModule.{0} P₂)
    (L : LeviProductPresentation (Q.leviPairConjugation C.realAdjoint)
      (originalSymplecticPairConjugation (centralRank μ)) γ₂ (I.selectedLevi h23).inducing Y W)
    (hY : Y.IsIrreducible) (hYadm : HasFiniteMultiplicities Y.coaction) (hW : W.IsIrreducible)
    (ε₁ : K₁ →* WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (centralRank μ)) →ₐ[ℂ] ℂ))
    (hsep₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hc₁ : ∀ a, Continuous fun k ↦ (ε₁ k).ofConv a)
    (hr₁ : ∀ k, (originalSymplecticPairConjugation (centralRank μ)).coordinate.point (ε₁ k) = ε₁ k)
    (ε₂ : K₂ →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hsep₂ : SeparatingPointFamily fun k ↦ (ε₂ k).ofConv)
    (hc₂ : ∀ a, Continuous fun k ↦ (ε₂ k).ofConv a)
    (hr₂ : ∀ k, γ₂.coordinate.point (ε₂ k) = ε₂ k)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra (centralRank μ)))
    (σ : CompactType A₂) (hσ : σ.Occurs W.coaction)
    (δp τp : CompactType (compactSymplecticCoordinateAlgebra (centralRank μ) ⊗[ℝ] A₂))
    (hδp : IsRationalProductCompactType δ σ δp) (hτp : IsRationalProductCompactType τ σ τp)
    (δmap : letI := (I.selectedLevi h23).lowestType.action
      letI := (productLeviCompactType L.coordinates δp).action
      TauCeti.Comodule.Hom ℂ B (Fin (I.selectedLevi h23).lowestType.dim → ℂ)
        (Fin (productLeviCompactType L.coordinates δp).dim → ℂ))
    (hδmap : letI := (I.selectedLevi h23).lowestType.action
      letI := (productLeviCompactType L.coordinates δp).action
      Function.Surjective δmap)
    (hτweight : C.IsLeviHighestWeight (productLeviCompactType L.coordinates τp)
      ((I.selectedLevi h23).lowestWeight +
        Sub.sub (α := C.Weight) (ω (fun i ↦ (Classical.choose hAmbient i : ℂ))) I.weight))
    (hres : MovingSignResidualSigns Y δ τ) :
    IndefiniteOn H.toForm (X.firstNoncompactLevel (D₀)) := by
  obtain ⟨F, _, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hres
  exact moving_sign_first_level_of_residual_signs I h23 H hH b hb μ hμ hAmbient Y W L hY hYadm hW
    ε₁ hsep₁ hc₁ hr₁ ε₂ hsep₂ hc₂ hr₂ F δ τ σ hσ δp τp hδp hτp δmap hδmap hτweight u v hu hv

/-- The spectral hypotheses and prescribed realization at zero give
the bounded central datum used in the deformation. Lemma 4.4 supplies
the ambient occurrence, and the two signs transfer through the given
bottom layer. -/
theorem proposition45_moving_sign
    {B V V₀ A₂ g₂ K₁ K₂ : Type} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V₀] [Module ℂ V₀]
    [CommRing A₂] [HopfAlgebra ℝ A₂] [LieRing g₂] [LieAlgebra ℂ g₂]
    [Group K₁] [TopologicalSpace K₁] [IsTopologicalGroup K₁] [T2Space K₁] [CompactSpace K₁]
    [MeasurableSpace K₁] [BorelSpace K₁]
    [Group K₂] [TopologicalSpace K₂] [IsTopologicalGroup K₂] [T2Space K₂] [CompactSpace K₂]
    [MeasurableSpace K₂] [BorelSpace K₂]
    {P₂ : PairCoordinates (ℂ ⊗[ℝ] A₂) g₂} {γ₂ : PairConjugation P₂}
    {Q : ProperThetaStableParabolic (P₀) B} {C : BottomLayerCartan (D₀) Q}
    {X : HarishChandraAction (P₀) V} (I : BottomLayerInput C X) (h23 : Theorem23Statement (P₀))
    (h44 : Lemma44Statement) (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (F : (I.selectedLevi h23).LeviForm) (hF : F.toForm.Nondegenerate)
    (μ : Fin (m + 1) → ℤ) (hμ : I.weight = ω (fun i ↦ (μ i : ℂ))) (hdom : Antitone μ)
    {s j b : ℕ} (hj : 0 < j) (η : Fin (centralRank μ) → ℤ) (hη : Antitone η)
    (horient : η = centralWeight μ ∨ η = dualWeight (centralWeight μ))
    (hlen : 2 * s + j + b = centralRank μ)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (Y : HarishChandraAction (originalSymplecticCartanPair (centralRank μ)) V₀)
    (W : GKModule.{0} P₂)
    (L : LeviProductPresentation (Q.leviPairConjugation C.realAdjoint)
      (originalSymplecticPairConjugation (centralRank μ)) γ₂ (I.selectedLevi h23).inducing Y.toGKModule W)
    (hY : Y.IsIrreducible) (hW : W.IsIrreducible)
    (ε₁ : K₁ →* WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (centralRank μ)) →ₐ[ℂ] ℂ))
    (hsep₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hc₁ : ∀ a, Continuous fun k ↦ (ε₁ k).ofConv a)
    (hr₁ : ∀ k, (originalSymplecticPairConjugation (centralRank μ)).coordinate.point (ε₁ k) = ε₁ k)
    (ε₂ : K₂ →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hsep₂ : SeparatingPointFamily fun k ↦ (ε₂ k).ofConv)
    (hc₂ : ∀ a, Continuous fun k ↦ (ε₂ k).ofConv a)
    (hr₂ : ∀ k, γ₂.coordinate.point (ε₂ k) = ε₂ k)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra (centralRank μ)))
    (hδLowest : (originalNativeCompactWeightData (centralRank μ)).IsLowest Y.compactAction δ)
    (hδ : (originalNativeCompactWeightData (centralRank μ)).IsHighestWeight δ
      (originalNativeCompactWeight (centralRank μ) (fun i ↦ (η i : ℂ))))
    (hτ : (originalNativeCompactWeightData (centralRank μ)).IsHighestWeight τ
      (originalNativeCompactWeight (centralRank μ) (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (σ : CompactType A₂) (hσ : σ.Occurs W.coaction)
    (δp τp : CompactType (compactSymplecticCoordinateAlgebra (centralRank μ) ⊗[ℝ] A₂))
    (hδp : IsRationalProductCompactType δ σ δp) (hτp : IsRationalProductCompactType τ σ τp)
    (δmap : letI := (I.selectedLevi h23).lowestType.action
      letI := (productLeviCompactType L.coordinates δp).action
      TauCeti.Comodule.Hom ℂ B (Fin (I.selectedLevi h23).lowestType.dim → ℂ)
        (Fin (productLeviCompactType L.coordinates δp).dim → ℂ))
    (hδmap : letI := (I.selectedLevi h23).lowestType.action
      letI := (productLeviCompactType L.coordinates δp).action
      Function.Surjective δmap)
    (hτweight : ∀ hA : SignAmbientOccurrence μ η (signDetectingWeight s j b),
      C.IsLeviHighestWeight (productLeviCompactType L.coordinates τp)
        ((I.selectedLevi h23).lowestWeight +
          Sub.sub (α := C.Weight) (ω (fun i ↦ (Classical.choose hA i : ℂ))) I.weight))
    (ℓ h : ℝ) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h)
    (h23c : Theorem23Statement (originalSymplecticCartanPair (centralRank μ)))
    (Λ : Module.Dual ℂ (originalNativeFullCartan (centralRank μ)))
    (hΛ : Y.HasInfinitesimalCharacter
      ((originalLowestPositiveCartan (centralRank μ) η hη).centralCharacter Λ))
    (hΛreal : ∀ k, ((originalNativeFullWeightBasis (centralRank μ)).repr Λ k).im = 0)
    (hΛgap : ∀ k, |((originalNativeFullWeightBasis (centralRank μ)).repr Λ k).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis (centralRank μ)).repr Λ k).re|)
    {start : MovingSignInitialQuotient Y.toGKModule}
    (hinit : CentralMovingSignInitialDatum η hη hlen hform Y h23c δ hY hδLowest hδ Λ h start)
    (hhalf : CentralFineRestoredHalfBound η hη hlen hform Y h23c δ hY hδLowest hδ ℓ) :
    IndefiniteOn H.toForm (X.firstNoncompactLevel (D₀)) := by
  obtain ⟨_, hupper, hlower⟩ := h44 (m + 1) μ hdom
  have hA := sign_ambient_occurrence μ hdom η hj hlen hform horient hupper hlower
  have hCut := centralMovingSignDatum_of_spectral_cut η hη hlen hform Y h23c δ hY hδLowest hδ
    Λ hΛ hΛreal hΛgap hinit hhalf
  have hres := moving_sign_residual_of_central_datum η hη hlen hform hj Y.toGKModule δ τ
    hδLowest hδ hτ ℓ h hℓ hgap hCut
  exact moving_sign_ambient_of_residual_witness I h23 H hH F hF μ hμ hA Y.toGKModule W L
    hY Y.admissible hW
    ε₁ hsep₁ hc₁ hr₁ ε₂ hsep₂ hc₂ hr₂ δ τ σ hσ δp τp hδp hτp δmap hδmap (hτweight hA) hres

end Transfer

/-- The original compact type for the reflected orientation corresponds
under compact duality to the same detecting highest weight. -/
private theorem signDetectingType_highest_after_reflection {r s j b : ℕ}
    (τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (h : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (dualWeight (signDetectingWeight s j b) i : ℂ)))) :
    (originalNativeCompactWeightData r).IsHighestWeight (centralDualCompactType τ)
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight s j b i : ℂ))) := by
  simpa only [dualWeight, Fin.rev_rev, neg_neg] using
    centralDualCompact_highest_integral r τ (dualWeight (signDetectingWeight s j b)) h

section ActualCentralTransfer

variable {m : ℕ}
local notation "n" => m + 1
variable (μ : Fin (m + 1) → ℤ) (hμ : Antitone μ) (hf : signedContent μ ≠ 0)
  (hc : centralContentValue ∘ signedContent μ ≠ 0)
local notation "c" => centralContentValue ∘ signedContent μ
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "r" => Finset.card (contentLevelIndexSet c 0)
local notation "a" => zeroContentProductAxes c
local notation "d₀" => c ∘ Equiv.symm a ∘ Sum.inr
local notation "h₀" => zeroContentProductAxes_zero_grading c
local notation "η" => centralContentFactorWeight μ
local notation "hη" => centralContentFactorWeight_antitone μ hμ
local notation "ω" => originalNativeCompactWeight n
local notation "ωμ" => ω (fun i ↦ (μ i : ℂ))
local notation "α" => ω (fun i ↦ (signedContent μ i : ℂ))
local notation "Qf" => originalContentParabolic n μ hμ hf
local notation "Cf" => originalContentBottomLayerCartan n μ hμ hf

variable {V : Type} [AddCommGroup V] [Module ℂ V] {X : HarishChandraAction (originalSymplecticCartanPair (m + 1)) V}
  (δa : CompactType (compactSymplecticCoordinateAlgebra (m + 1))) (hX : X.IsIrreducible)
  (hδa : (originalNativeCompactWeightData (m + 1)).IsLowest X.compactAction δa) (hμa : (originalNativeCompactWeightData (m + 1)).IsHighestWeight δa
    (originalNativeCompactWeight (m + 1) (fun i ↦ (μ i : ℂ))))
  (h23 : Theorem23Statement (originalSymplecticCartanPair (m + 1)))
local notation "I" => centralContentBottomLayerInput n μ hμ hc X δa hX hδa hμa
local notation "Z" => BottomLayerInput.selectedLevi I h23
variable (S : CentralContentSelectedFactors μ hμ hc
    ((centralContentBottomLayerInput (m + 1) μ hμ hc X δa hX hδa hμa).selectedLevi h23))
  (L : CentralCutLowestProduct μ hμ hc δa hX hδa hμa h23 S)
local notation "Y" => zeroGradeHarishChandraAction d₀ h₀ S.W S.W_harishChandra
local notation "δ" => zeroGradeCompactType d₀ h₀ L.central
local notation "hY" => zeroGradeHarishChandraAction_irreducible d₀ h₀ S.W S.W_harishChandra S.W_irreducible

/-- The moving-sign contradiction for the actual selected central
factor in the direct orientation. The spectral bounds are supplied in
ambient coordinates, and the quotient at zero is the prescribed one. -/
theorem proposition45_moving_sign_actual_central_cut
    (h44 : Lemma44Statement) (h23p : Theorem23PacketStagesStatement P)
    (h23c : Theorem23Statement (originalSymplecticCartanPair r))
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (Zf : CorrespondingLeviDatum Cf X ωμ α)
    {s j b : ℕ} (hj : 0 < j) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hΛ : X.HasInfinitesimalCharacter ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hΛreal : ∀ i, ((originalNativeFullWeightBasis n).repr Λ i).im = 0)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
    (hgap : ∀ i, |((originalNativeFullWeightBasis n).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis n).repr Λ i).re|)
    (hlow : ∀ i, |signedContent μ i| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr (Zf.parameter + (Qf).rhoU) i).re| ≤ ℓ)
    {start : MovingSignInitialQuotient (Y).toGKModule}
    (hinit : CentralMovingSignInitialDatum η hη hlen hform Y h23c δ hY L.lowestCentral L.highestCentral
      (zeroFactorFullParameter c (Zf.parameter + (Qf).rhoU)) h start) :
    ∃ hA : SignAmbientOccurrence μ (centralWeight μ) (signDetectingWeight s j b),
      MovingSignRayFrom start δ τ ∧ SignAmbientTypeOccurs X μ hA ∧
        IndefiniteOn H.toForm (X.firstNoncompactLevel D) := by
  have hrank := centralContentValue_zero_card μ
  have hlen' : 2 * s + j + b = centralRank μ := hlen.trans hrank
  have hform' (i : Fin (centralRank μ)) : centralWeight μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
    simpa [centralContentFactorWeight, Function.comp_apply] using hform (Fin.cast hrank.symm i)
  obtain ⟨_, hupper, hlower⟩ := h44 n μ hμ
  have hA := sign_ambient_occurrence μ hμ (centralWeight μ) hj hlen' hform' (Or.inl rfl) hupper hlower
  have hRay := moving_sign_ray_of_selected_central_cut μ hμ hf hc Z S h23 h23p h23c
    δa hX hδa hμa Zf hj hlen hform δ τ hY L.lowestCentral L.highestCentral hτ Λ hΛ hΛreal hℓ hwidth hgap hlow hinit
  refine ⟨hA, hRay, moving_sign_first_level_of_actual_central_factor
    μ hμ hc δa hX hδa hμa h23 S L H hH hA τ ?_ hRay.residualSigns⟩
  rw [signAmbientOccurrence_direct_central_row μ hμ hj hlen hform hA]
  exact hτ

/-- The final transfer in the dual orientation. The residual forms and
compact types here are on the original central module. The horizontal
strip is the dual of the oriented detecting strip. -/
theorem proposition45_moving_sign_reflected_transfer
    (h44 : Lemma44Statement) (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    {s j b : ℕ} (hj : 0 < j) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, dualWeight η i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (dualWeight (signDetectingWeight s j b) i : ℂ))))
    {start : MovingSignInitialQuotient ((centralDualFunctor r).obj (Y).toGKModule)}
    (hRay : MovingSignRayFrom start (centralDualCompactType δ) (centralDualCompactType τ)) :
    ∃ hA : SignAmbientOccurrence μ (dualWeight (centralWeight μ)) (signDetectingWeight s j b),
      SignAmbientTypeOccurs X μ hA ∧ IndefiniteOn H.toForm (X.firstNoncompactLevel D) := by
  have e := centralContentValue_zero_card μ
  have hlen' : 2 * s + j + b = centralRank μ := hlen.trans e
  have hform' (i : Fin (centralRank μ)) : dualWeight (centralWeight μ) i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
    have hrev := (Fin.cast_rev i e.symm).symm
    simpa only [dualWeight, hrev, centralContentFactorWeight, Function.comp_apply, Fin.cast_cast,
      Fin.cast_eq_self, Fin.val_cast] using hform (Fin.cast e.symm i)
  obtain ⟨_, hupper, hlower⟩ := h44 n μ hμ
  have hA := sign_ambient_occurrence μ hμ (dualWeight (centralWeight μ))
    hj hlen' hform' (Or.inr rfl) hupper hlower
  refine ⟨hA, moving_sign_first_level_of_actual_central_factor
    μ hμ hc δa hX hδa hμa h23 S L H hH hA τ ?_ (centralDual_reflectedSigns hRay.residualSigns)⟩
  rw [signAmbientOccurrence_reflected_central_row μ hμ hj hlen hform hA]
  exact hτ

local notation "ηᵈ" => dualWeight η
local notation "hηᵈ" => dualWeight_antitone η hη
local notation "Yᵈ" => centralDualHarishChandraAction r Y
local notation "δᵈ" => centralDualCompactType δ
local notation "hYᵈ" => centralDualHarishChandraAction_irreducible r Y hY
local notation "hδᵈ" => centralDualHC_lowest r Y δ L.lowestCentral
local notation "hwtᵈ" => centralDualCompact_highest_integral r δ η L.highestCentral
local notation "Dᵣ" => originalNativeCompactWeightData r
local notation "ωᵣ" => originalNativeCompactWeight r

private theorem centralCut_reflected_signedContent_ne_zero
    (h : signedContent ηᵈ ≠ 0) : signedContent η ≠ 0 := by
  intro h'
  apply h
  funext i
  change signedContent ηᵈ i = 0
  rw [dualWeight_signedContent, show signedContent η i.rev = 0 from congrFun h' i.rev, neg_zero]

set_option maxHeartbeats 650000 in
/-- Restrict the original fine character at the central cut and transfer
its bound through the reflected packet and the grading-preserving
change of chamber. The original ordinary quotient is unaffected. -/
theorem centralCut_reflected_half_bound_of_transport
    (h23p : Theorem23PacketStagesStatement P)
    (h23c : Theorem23Statement (originalSymplecticCartanPair r))
    (h23cp : Theorem23PacketStagesStatement (originalSymplecticCartanPair r))
    (Zf : CorrespondingLeviDatum Cf X ωμ α)
    {s j b : ℕ} (hlen : 2 * s + j + b = r)
    (hform : ∀ i, ηᵈ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    {ℓ : ℝ}
    (hlow : ∀ i, |signedContent μ i| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr (Zf.parameter + (Qf).rhoU) i).re| ≤ ℓ) :
    CentralFineRestoredHalfBound ηᵈ hηᵈ hlen hform Yᵈ h23c δᵈ hYᵈ hδᵈ hwtᵈ ℓ := by
  exact reflected_half_bound_of_selected_central_factor μ hμ hf hc Z S h23 h23p h23c h23cp
    δa hX hδa hμa Zf hlen hform δ hY L.lowestCentral L.highestCentral hlow

/-- The reflected deformation on the actual central factor of the
original ambient module. The native spectral gap is carried by the
dual equivalence. The half-content estimate is on the fine inducing
module of this same reflected central factor. -/
theorem proposition45_moving_sign_actual_reflected_cut
    (h44 : Lemma44Statement) (h23p : Theorem23PacketStagesStatement P)
    (h23c : Theorem23Statement (originalSymplecticCartanPair r))
    (h23cp : Theorem23PacketStagesStatement (originalSymplecticCartanPair r))
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (Zf : CorrespondingLeviDatum Cf X ωμ α)
    {s j b : ℕ} (hj : 0 < j) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, ηᵈ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hτ : (Dᵣ).IsHighestWeight τ
      (ωᵣ (fun i ↦ (dualWeight (signDetectingWeight s j b) i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hΛ : X.HasInfinitesimalCharacter ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hΛreal : ∀ i, ((originalNativeFullWeightBasis n).repr Λ i).im = 0)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
    (hgap : ∀ i, |((originalNativeFullWeightBasis n).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis n).repr Λ i).re|)
    (reflectedParameter : Module.Dual ℂ (originalNativeFullCartan r))
    («hλ» : (Yᵈ).HasInfinitesimalCharacter ((originalLowestPositiveCartan r ηᵈ hηᵈ).centralCharacter reflectedParameter))
    {start : MovingSignInitialQuotient (Yᵈ).toGKModule}
    (hinit : CentralMovingSignInitialDatum ηᵈ hηᵈ hlen hform Yᵈ h23c δᵈ hYᵈ hδᵈ hwtᵈ reflectedParameter h start)
    (hlow : ∀ i, |signedContent μ i| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr (Zf.parameter + (Qf).rhoU) i).re| ≤ ℓ) :
    ∃ hA : SignAmbientOccurrence μ (dualWeight (centralWeight μ)) (signDetectingWeight s j b),
      MovingSignRayFrom start δᵈ (centralDualCompactType τ) ∧ SignAmbientTypeOccurs X μ hA ∧
        IndefiniteOn H.toForm (X.firstNoncompactLevel D) := by
  let ψ := zeroFactorFullParameter c
    (@Add.add (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance Zf.parameter (Qf).rhoU)
  have hspec := centralContentSelectedFactor_real_character_gap μ hμ hf hc Z S
    h23p δa hX hδa hμa Zf Λ hΛ hΛreal hgap
  have hDualGap := centralDual_preserves_real_gap η hη Y hY ψ hspec.1 hspec.2.1 hspec.2.2
    reflectedParameter «hλ»
  have hτDual : (Dᵣ).IsHighestWeight (centralDualCompactType τ)
      (ωᵣ (fun i ↦ (signDetectingWeight s j b i : ℂ))) :=
    signDetectingType_highest_after_reflection τ hτ
  have hhalf := centralCut_reflected_half_bound_of_transport μ hμ hf hc δa hX hδa hμa h23 S L
    h23p h23c h23cp Zf hlen hform hlow
  have hRay := moving_sign_hc_ray ηᵈ hηᵈ hlen hform Yᵈ h23c δᵈ (centralDualCompactType τ)
    hYᵈ hδᵈ hwtᵈ hτDual hj reflectedParameter «hλ» hDualGap.1 hℓ hwidth hDualGap.2 hinit hhalf
  obtain ⟨hA, hI⟩ := proposition45_moving_sign_reflected_transfer μ hμ hc δa hX hδa hμa
    h23 S L h44 H hH hj hlen hform τ hτ hRay
  exact ⟨hA, hRay, hI⟩

end ActualCentralTransfer

section Proposition45

variable {m : ℕ}
local notation "n" => m + 1
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "A" => compactSymplecticCoordinateAlgebra n
open GKModule

private theorem proposition45_exterior_eq_zero (μ : Fin n → ℤ)
    (h : centralContentValue ∘ signedContent μ = 0) :
    positiveIndices μ = ∅ ∧ negativeIndices μ = ∅ := by
  constructor <;> apply Finset.eq_empty_iff_forall_notMem.mpr
  · intro i hi
    have hpos := (Finset.mem_filter.mp hi).2
    have hz := congrFun h i
    change centralContentValue (signedContent μ i) = 0 at hz
    rw [centralContentValue, if_pos hpos] at hz
    norm_num at hz
  · intro i hi
    have hneg : signedContent μ i < -1 / 2 := (Finset.mem_filter.mp hi).2
    have hz := congrFun h i
    have hnot : ¬ 1 / 2 < signedContent μ i := not_lt.mpr (hneg.le.trans (by norm_num))
    change centralContentValue (signedContent μ i) = 0 at hz
    rw [centralContentValue, if_neg hnot, if_pos hneg] at hz
    norm_num at hz

private theorem proposition45_whole_rank (μ : Fin n → ℤ)
    (h : centralContentValue ∘ signedContent μ = 0) : centralRank μ = n := by
  obtain ⟨h_pos, h_neg⟩ := proposition45_exterior_eq_zero μ h
  simp [centralRank, h_pos, h_neg]

private theorem proposition45_whole_index (μ : Fin n → ℤ)
    (h : centralContentValue ∘ signedContent μ = 0) (i : Fin (centralRank μ)) :
    centralIndex μ i = Fin.cast (proposition45_whole_rank μ h) i := by
  obtain ⟨h_pos, _⟩ := proposition45_exterior_eq_zero μ h
  apply Fin.ext
  simp [centralIndex, h_pos]

private theorem proposition45_whole_central (μ : Fin n → ℤ)
    (h : centralContentValue ∘ signedContent μ = 0)
    (i : Fin (centralRank μ)) :
    centralWeight μ i = μ (Fin.cast (proposition45_whole_rank μ h) i) := by
  obtain ⟨h_pos, h_neg⟩ := proposition45_exterior_eq_zero μ h
  simp [centralWeight, h_pos, h_neg, proposition45_whole_index μ h]

private theorem signDetectingWeight_cast {r₁ r₂ : ℕ} (s j b : ℕ)
    (e : r₁ = r₂) (i : Fin r₂) :
    signDetectingWeight s j b i = signDetectingWeight s j b (Fin.cast e.symm i) := by
  cases e
  rfl

private theorem proposition45_whole_ambient_direct (μ : Fin n → ℤ)
    (hc : centralContentValue ∘ signedContent μ = 0)
    (hne : centralWeight μ ≠ dualWeight (centralWeight μ))
    {τ₀ : Fin (centralRank μ) → ℤ} (hA : SignAmbientOccurrence μ (centralWeight μ) τ₀) :
    Classical.choose hA = fun i ↦ τ₀ (Fin.cast (proposition45_whole_rank μ hc).symm i) := by
  funext i
  rcases (Classical.choose_spec hA).2.2.1 with h | h
  · have hi := h.2 (Fin.cast (proposition45_whole_rank μ hc).symm i)
    simp only [proposition45_whole_central μ hc, proposition45_whole_index μ hc,
      Fin.cast_cast, Fin.cast_eq_self] at hi
    omega
  · exact (hne h.1).elim

private theorem proposition45_whole_ambient_reflected (μ : Fin n → ℤ)
    (hc : centralContentValue ∘ signedContent μ = 0)
    (hne : dualWeight (centralWeight μ) ≠ centralWeight μ)
    {τ₀ : Fin (centralRank μ) → ℤ} (hA : SignAmbientOccurrence μ (dualWeight (centralWeight μ)) τ₀) :
    Classical.choose hA = fun i ↦ -(τ₀ (Fin.cast (proposition45_whole_rank μ hc).symm i).rev) := by
  funext i
  let a := (Fin.cast (proposition45_whole_rank μ hc).symm i).rev
  rcases (Classical.choose_spec hA).2.2.1 with h | h
  · exact (hne h.1).elim
  · have ha : Fin.cast (proposition45_whole_rank μ hc) a.rev = i := by simp [a]
    have hi := h.2 a
    rw [dualWeight, proposition45_whole_central μ hc, proposition45_whole_index μ hc, ha] at hi
    change Classical.choose hA i = -(τ₀ a)
    omega

/-- The moving ray of the prescribed central quotient and the ambient
first noncompact level. The central module and its two compact types
are fixed before the existential quantifiers over the ray and its maps. -/
def Proposition45Detection (μ : Fin n → ℤ)
    {V : Type} [AddCommGroup V] [Module ℂ V] {X : HarishChandraAction P V}
    (H : X.InvariantHermitianForm) (η τ₀ : Fin (centralRank μ) → ℤ)
    {r : ℕ} (Y : GKModule.{0} (originalSymplecticCartanPair r).pairCoordinates)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (start : MovingSignInitialQuotient Y) : Prop :=
  ∃ hA : SignAmbientOccurrence μ η τ₀, MovingSignRayFrom start δ τ ∧
    SignAmbientTypeOccurs X μ hA ∧ IndefiniteOn H.toForm (X.firstNoncompactLevel D)

variable (μ : Fin (m + 1) → ℤ) (hμ : Antitone μ)
  {V : Type} [addV : AddCommGroup V] [moduleV : Module ℂ V] (X : HarishChandraAction (originalSymplecticCartanPair (m + 1)) V)
  (δ : CompactType (compactSymplecticCoordinateAlgebra (m + 1))) (hX : X.IsIrreducible)
  (hδ : (originalNativeCompactWeightData (m + 1)).IsLowest X.compactAction δ)
  (hwt : (originalNativeCompactWeightData (m + 1)).IsHighestWeight δ (originalNativeCompactWeight (m + 1) (fun i ↦ (μ i : ℂ))))
  (h23 : ∀ r : ℕ, Theorem23Statement (originalSymplecticCartanPair r))
  (hpacket : ∀ r : ℕ, Theorem23PacketStagesStatement (originalSymplecticCartanPair r))

local notation "I_f" hf =>
  originalContentBottomLayerInput n μ hμ hf X δ hX hδ hwt
local notation "Z_f" hf => BottomLayerInput.selectedLevi (I_f hf) (h23 n)
set_option quotPrecheck false in
local notation "Ψ" hf => (Z_f hf).parameter + (originalContentParabolic n μ hμ hf).rhoU
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Proposition 4.3 bounds the fine character before restriction to the central factor. -/
private theorem proposition45_half_bound
    {m : ℕ} (μ : Fin (Nat.succ m) → ℤ) (hμ : Antitone μ)
    {V : Type} [addV : AddCommGroup V] [moduleV : Module ℂ V]
    (X : HarishChandraAction (originalSymplecticCartanPair (Nat.succ m)) V)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m)))
    (hX : X.IsIrreducible)
    (hδ : (originalNativeCompactWeightData (Nat.succ m)).IsLowest X.compactAction δ)
    (hwt : (originalNativeCompactWeightData (Nat.succ m)).IsHighestWeight δ
      (originalNativeCompactWeight (Nat.succ m) (fun i ↦ (μ i : ℂ))))
    (h23 : ∀ rank : ℕ, Theorem23Statement (originalSymplecticCartanPair rank))
    (hpacket : ∀ rank : ℕ, Theorem23PacketStagesStatement (originalSymplecticCartanPair rank))
    (hf : signedContent μ ≠ 0)
    (hu : @Proposition43UnitaryInputs (Nat.succ m) μ hμ V addV moduleV X δ hX hδ hwt (h23 (Nat.succ m)) hf)
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ X.firstNoncompactLevel (originalNativeCompactWeightData (Nat.succ m)), v ≠ 0 → 0 < (H.toForm v v).re)
    (Λ : Module.Dual ℂ (originalNativeFullCartan (Nat.succ m)))
    (hΛ : X.HasInfinitesimalCharacter ((originalLowestPositiveCartan (Nat.succ m) μ hμ).centralCharacter Λ))
    (hΛreal : ∀ i, ((originalNativeFullWeightBasis (Nat.succ m)).repr Λ i).im = 0)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
    (hgap : ∀ i, |((originalNativeFullWeightBasis (Nat.succ m)).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis (Nat.succ m)).repr Λ i).re|) :
    ∀ i, |signedContent μ i| = 1 / 2 → |((originalNativeFullWeightBasis (Nat.succ m)).repr ((BottomLayerInput.selectedLevi
        (originalContentBottomLayerInput (Nat.succ m) μ hμ hf X δ hX hδ hwt) (h23 (Nat.succ m))).parameter + (originalContentParabolic (Nat.succ m) μ hμ hf).rhoU) i).re| ≤ ℓ := by
  let c := signedContent μ
  let F := contentChainGrading c
  let hm := contentChainGrading_monotone c
  let ho := contentChainGrading_odd c
  let hs := contentChainTransform_ne_zero c hf
  let I := contentTransformBottomLayerInput (Nat.succ m) μ hμ F hm ho hs X δ hX hδ hwt
  let Iraw := contentTransformBottomLayerInput (Nat.succ m) μ hμ id monotone_id (fun _ ↦ rfl) hf X δ hX hδ hwt
  let Z := (originalContentBottomLayerInput (Nat.succ m) μ hμ hf X δ hX hδ hwt).selectedLevi (h23 (Nat.succ m))
  have hw : 1 < h - ℓ := lt_sub_iff_add_lt.mpr ((add_comm 1 ℓ).trans_lt hwidth)
  exact contentChain_half_content_bound μ hμ hf X δ hX hδ hwt (h23 (Nat.succ m)) (hpacket (Nat.succ m))
    Z I rfl rfl Iraw rfl H hH hpos Λ hΛ hΛreal hu.1 hu.2 hℓ hw hgap

variable (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
  (hpos : ∀ v ∈ X.firstNoncompactLevel (originalNativeCompactWeightData (m + 1)), v ≠ 0 → 0 < (H.toForm v v).re)
  (Λ : Module.Dual ℂ (originalNativeFullCartan (m + 1)))
  (hΛ : X.HasInfinitesimalCharacter ((originalLowestPositiveCartan (m + 1) μ hμ).centralCharacter Λ))
  (hΛreal : ∀ i, ((originalNativeFullWeightBasis (m + 1)).repr Λ i).im = 0)
  {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
  (hgap : ∀ i, |((originalNativeFullWeightBasis (m + 1)).repr Λ i).re| ≤ ℓ ∨
    h ≤ |((originalNativeFullWeightBasis (m + 1)).repr Λ i).re|)
  (hu : ∀ hf : signedContent μ ≠ 0,
    @Proposition43UnitaryInputs (m + 1) μ hμ V addV moduleV X δ hX hδ hwt (h23 (m + 1)) hf)

local notation "c" => centralContentValue ∘ signedContent μ
local notation "r" => Finset.card (contentLevelIndexSet c 0)
local notation "d₀" => c ∘ Equiv.symm (zeroContentProductAxes c) ∘ Sum.inr
local notation "hd₀" => zeroContentProductAxes_zero_grading c
local notation "I_c" hc => centralContentBottomLayerInput n μ hμ hc X δ hX hδ hwt
local notation "η" => centralContentFactorWeight μ
local notation "hη" => centralContentFactorWeight_antitone μ hμ
local notation "Dᵣ" => originalNativeCompactWeightData r
local notation "ωᵣ" => originalNativeCompactWeight r
local notation "Xᵈ" => centralDualHarishChandraAction n X
local notation "δᵈ" => centralDualCompactType δ
local notation "μᵈ" => dualWeight μ
local notation "hμᵈ" => dualWeight_antitone μ hμ
local notation "hXᵈ" => centralDualHarishChandraAction_irreducible n X hX
local notation "hδᵈ" => centralDualCompact_lowest n X.compactAction δ hδ
local notation "hwtᵈ" => centralDualCompact_highest_integral n δ μ hwt

set_option maxHeartbeats 650000 in
include hH hpos Λ hΛ hΛreal hℓ hwidth hgap hu hpacket in
/-- The half-content estimate for the whole central module in either
orientation, obtained for the selected inducing modules. -/
private theorem proposition45_whole_half_bound {s j b : ℕ}
    (hlen : 2 * s + j + b = n) :
    (∀ hform : ∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
      CentralFineRestoredHalfBound μ hμ hlen hform X (h23 n) δ hX hδ hwt ℓ) ∧
    (∀ hform : ∀ i, μᵈ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
      CentralFineRestoredHalfBound μᵈ hμᵈ hlen hform Xᵈ (h23 n) δᵈ hXᵈ hδᵈ hwtᵈ ℓ) := by
  have hbound (hf : signedContent μ ≠ 0) := proposition45_half_bound μ hμ X δ hX hδ hwt h23 hpacket
    hf (hu hf) H hH hpos Λ hΛ hΛreal hℓ hwidth hgap
  constructor
  · intro hform hp
    let hf := central_signedContent_ne_zero s hp μ hlen hform
    exact ⟨(Z_f hf).parameter, (Z_f hf).character, hbound hf⟩
  · intro hform
    refine dual_half_bound_of_selected_character μ hμ hlen hform X (h23 n) (hpacket n) δ hX hδ hwt ℓ ?_
    intro hf
    exact ⟨(Z_f hf).parameter, (Z_f hf).character, hbound hf⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
open scoped CategoryTheory.MonObj in
/-- Compare the real invariant form carrying the residual signs with the given form. -/
private theorem proposition45_whole_signs
    {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (X : HarishChandraAction (originalSymplecticCartanPair (Nat.succ m)) V)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m)))
    (hX : X.IsIrreducible)
    (hδ : (originalNativeCompactWeightData (Nat.succ m)).IsLowest X.compactAction δ)
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (τ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m))) (hτ : CompactWeightData.IsNeighbor («P» := (originalSymplecticCartanPair (Nat.succ m))) (originalNativeCompactWeightData (Nat.succ m)) δ τ)
    (hSigns : let Y := HarishChandraAction.toGKModule («P» := (originalSymplecticCartanPair (Nat.succ m))) (W := V) X
      MovingSignResidualSigns («r» := (Nat.succ m)) Y δ τ) :
    τ.Occurs (V := V) X.compactAction ∧
      IndefiniteOn (X := V) H.toForm (HarishChandraAction.firstNoncompactLevel («P» := (originalSymplecticCartanPair (Nat.succ m))) (V := V) X (originalNativeCompactWeightData (Nat.succ m))) := by
  obtain ⟨F, hF, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hSigns
  let form : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := F.toForm
  have hv₀ : (v : V) ≠ 0 := by
    intro hz
    have hzero : form (v : V) (v : V) = 0 :=
      (congrArg (fun x : V ↦ form x x) hz).trans (by simp only [map_zero])
    have hnegative : (form (v : V) (v : V)).re < 0 := hv
    exact (lt_irrefl (0 : ℝ)) (by simpa only [hzero, Complex.zero_re] using hnegative)
  have hvτ : (v : V) ∈ τ.isotypic X.compactAction := v.property
  have hocc : τ.Occurs X.compactAction :=
    rationalCompactType_occurs_of_isotypic_ne_zero («A» := ((compactSymplecticCoordinateAlgebra (Nat.succ m)) : Type)) (U := V) (v := (v : V))
      X.compactAction τ hvτ hv₀
  constructor
  · exact hocc
  ·
    have hFne : F.toForm ≠ 0 := by
      intro hz
      simp [hz] at hu
    have hHne : H.toForm ≠ 0 := by
      intro hz
      letI : Nontrivial V := hX.1
      obtain ⟨w, hw⟩ := exists_ne (0 : V)
      exact hw (hH.1 w (by simp [hz]))
    let XG := Spec (CommRingCat.of (compactSymplecticCoordinateAlgebra (Nat.succ m)))
    let K := points ℝ XG ℝ
    letI : TopologicalSpace K := realPointsTopology XG
    letI : T2Space K := realPoints_t2Space XG
    letI : IsTopologicalGroup K := realPoints_isTopologicalGroup (G := XG)
    letI : CompactSpace K := compactSpace_originalCompactRealPoints (Nat.succ m)
    letI : MeasurableSpace K := borel K
    letI : BorelSpace K := ⟨rfl⟩
    let ε := CompactRealPoints.pointHom (compactSymplecticCoordinateAlgebra (Nat.succ m))
    let φ := (Spec.mapMulEquiv (R := ℝ) (S := (compactSymplecticCoordinateAlgebra (Nat.succ m))) (T := ℝ)).symm
    have hsep : SeparatingPointFamily (fun k ↦ (ε k).ofConv) :=
      fun a b h ↦ compactOriginalRealPoints_separating (Nat.succ m) a b (fun k ↦ by
        have hk := h (φ.symm (WithConv.toConv k))
        change complexPoint (compactSymplecticCoordinateAlgebra (Nat.succ m)) (φ (φ.symm (WithConv.toConv k))).ofConv a =
          complexPoint (compactSymplecticCoordinateAlgebra (Nat.succ m)) (φ (φ.symm (WithConv.toConv k))).ofConv b at hk
        simpa only [MulEquiv.apply_symm_apply] using hk)
    have hreal (k : K) : (originalSymplecticPairConjugation (Nat.succ m)).coordinate.point (ε k) = ε k :=
      complexificationConjugation_fixed_realPoint (φ k).ofConv
    let H' := H.toPairForm X (originalSymplecticCartanPair_real (Nat.succ m))
      (compactOriginalRealPoints_separating (Nat.succ m))
    obtain ⟨a, ha, hscale⟩ := GKModule.InvariantHermitianForm.pair_exists_nonzero_real_scalar
      ε hsep hreal F H' (CompactRealPoints.continuous_evaluation (compactSymplecticCoordinateAlgebra (Nat.succ m)))
      hX X.admissible hFne hHne
    have humem : (u : V) ∈ X.firstNoncompactLevel (originalNativeCompactWeightData (Nat.succ m)) :=
      X.isotypic_le_firstNoncompactLevel (originalNativeCompactWeightData (Nat.succ m)) hδ (Or.inl rfl) u.property
    have hvmem : (v : V) ∈ X.firstNoncompactLevel (originalNativeCompactWeightData (Nat.succ m)) :=
      X.isotypic_le_firstNoncompactLevel (originalNativeCompactWeightData (Nat.succ m)) hδ (Or.inr hτ) v.property
    have hdiag (w : V) : (H.toForm w w).re = a * (form w w).re := by
      change (H'.toForm w w).re = _
      rw [hscale]
      simp only [form, LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hindef := SectionThree.indefiniteOn_of_scaled_witnesses (J := V) (V := V)
      form H.toForm (LinearMap.id : V →ₗ[ℂ] V) (X.firstNoncompactLevel (originalNativeCompactWeightData (Nat.succ m)))
      a ha (u : V) (v : V) humem hvmem hu hv (hdiag u) (hdiag v)
    exact hindef


/-- The two oriented conclusions for a central factor equal to the whole module. -/
def Proposition45WholeDetection (s j b : ℕ) :
    (reflected : Bool) →
      MovingSignInitialQuotient (if reflected then (Xᵈ).toGKModule else X.toGKModule) → Prop
  | false, start => ∃ τ : CompactType A,
    (D).IsHighestWeight τ (originalNativeCompactWeight n (fun i ↦ (signDetectingWeight s j b i : ℂ))) ∧
    Proposition45Detection μ H (centralWeight μ) (signDetectingWeight s j b) X.toGKModule δ τ start
  | true, start => ∃ τ : CompactType A,
    (D).IsHighestWeight τ (originalNativeCompactWeight n (fun i ↦ (dualWeight (signDetectingWeight s j b) i : ℂ))) ∧
    Proposition45Detection μ H (dualWeight (centralWeight μ)) (signDetectingWeight s j b)
      (Xᵈ).toGKModule δᵈ (centralDualCompactType τ) start

/-- The chosen oriented ordinary datum when the central factor is the whole module. -/
def Proposition45ForWhole : Prop :=
  ∀ {s j b : ℕ}, 0 < j → ∀ (hlen : 2 * s + j + b = n) (reflected : Bool)
    (start : MovingSignInitialQuotient (if reflected then (Xᵈ).toGKModule else X.toGKModule)),
    (match reflected, start with
      | false, start =>
        ∃ hform : ∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
          CentralMovingSignInitialDatum μ hμ hlen hform X (h23 n) δ hX hδ hwt Λ h start
      | true, start =>
        ∃ hform : ∀ i, μᵈ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
          ∃ reflectedParameter, (Xᵈ).HasInfinitesimalCharacter ((originalLowestPositiveCartan n μᵈ hμᵈ).centralCharacter reflectedParameter) ∧
            CentralMovingSignInitialDatum μᵈ hμᵈ hlen hform Xᵈ (h23 n) δᵈ hXᵈ hδᵈ hwtᵈ reflectedParameter h start) →
    Proposition45WholeDetection μ X δ H s j b reflected start

include hH hpos Λ hΛ hΛreal hℓ hwidth hgap hu hpacket in
private theorem proposition45_whole_detection
    (h44 : Lemma44Statement) (hc : c = 0) :
    Proposition45ForWhole μ hμ X δ hX hδ hwt h23 H Λ (h := h) := by
  intro s j b hj hlen reflected start hdata
  have hr := proposition45_whole_rank μ hc
  have hlen' : 2 * s + j + b = centralRank μ := hlen.trans hr.symm
  obtain ⟨_, hup, hlo⟩ := h44 (Nat.succ m) μ hμ
  have hhalf := proposition45_whole_half_bound μ hμ X δ hX hδ hwt h23 hpacket
    H hH hpos Λ hΛ hΛreal hℓ hwidth hgap hu hlen
  have hDetect {ξ τ₀ : Fin (centralRank μ) → ℤ} (hA : SignAmbientOccurrence μ ξ τ₀)
      (τ : CompactType A)
      (ht : (D).IsHighestWeight τ (originalNativeCompactWeight n (fun i ↦ (Classical.choose hA i : ℂ))))
      (hs : MovingSignResidualSigns X.toGKModule δ τ) :
      SignAmbientTypeOccurs X μ hA ∧ IndefiniteOn H.toForm (X.firstNoncompactLevel D) := by
    have hN := (Classical.choose_spec hA).2.2.2 δ τ hwt ht
    obtain ⟨hocc, hI⟩ := proposition45_whole_signs X δ hX hδ H hH τ hN hs
    exact ⟨⟨τ, ht, hocc⟩, hI⟩
  obtain ⟨σ, hσ⟩ := exists_signDetectingCompactType hj hlen
  unfold Proposition45WholeDetection
  cases reflected with
  | false =>
    obtain ⟨hform, hinit⟩ := hdata
    have hf (i : Fin (centralRank μ)) : centralWeight μ i =
        if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 :=
      (proposition45_whole_central μ hc i).trans (hform _)
    have hA := sign_ambient_occurrence μ hμ (centralWeight μ) hj hlen' hf (Or.inl rfl) hup hlo
    have hR := moving_sign_hc_ray μ hμ hlen hform X (h23 (Nat.succ m)) δ σ
      hX hδ hwt hσ hj Λ hΛ hΛreal hℓ hwidth hgap hinit (hhalf.1 hform)
    have hrow := proposition45_whole_ambient_direct μ hc
      (sign_normal_weight_ne_dual hj hlen' (centralWeight μ) hf) hA
    have hrow' : Classical.choose hA = signDetectingWeight s j b :=
      hrow.trans (funext fun i ↦ (signDetectingWeight_cast s j b hr i).symm)
    exact ⟨σ, hσ, hA, hR, hDetect hA σ (by rw [hrow']; exact hσ) hR.residualSigns⟩
  | true =>
    obtain ⟨hform, reflectedParameter, «hλ», hinit⟩ := hdata
    let τ := centralDualCompactType σ
    have ht := centralDualCompact_highest_integral (Nat.succ m) σ (signDetectingWeight s j b) hσ
    have hf (i : Fin (centralRank μ)) : dualWeight (centralWeight μ) i =
        if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
      simpa only [dualWeight, proposition45_whole_central μ hc, Fin.cast_rev, Fin.val_cast]
        using hform (Fin.cast hr i)
    have hA := sign_ambient_occurrence μ hμ (dualWeight (centralWeight μ)) hj hlen'
      hf (Or.inr rfl) hup hlo
    have hDualGap := centralDual_preserves_real_gap μ hμ X hX Λ hΛ hΛreal hgap
      reflectedParameter «hλ»
    have htDual : (D).IsHighestWeight (centralDualCompactType τ)
        (originalNativeCompactWeight (Nat.succ m) (fun a ↦ (signDetectingWeight s j b a : ℂ))) :=
      signDetectingType_highest_after_reflection τ ht
    have hR := moving_sign_hc_ray μᵈ hμᵈ hlen hform Xᵈ (h23 (Nat.succ m))
      δᵈ (centralDualCompactType τ) hXᵈ hδᵈ hwtᵈ htDual hj reflectedParameter «hλ»
      hDualGap.1 hℓ hwidth hDualGap.2 hinit (hhalf.2 hform)
    have hne : dualWeight (centralWeight μ) ≠ centralWeight μ := by
      intro heq
      apply sign_normal_weight_ne_dual hj hlen' (dualWeight (centralWeight μ)) hf
      exact heq.trans (by funext i; simp only [dualWeight, Fin.rev_rev, neg_neg])
    have hrow := proposition45_whole_ambient_reflected μ hc hne hA
    have hrow' : Classical.choose hA = dualWeight (signDetectingWeight s j b) :=
      hrow.trans (funext fun i ↦ congrArg Neg.neg
        ((congrArg (fun k : Fin (centralRank μ) ↦ signDetectingWeight s j b k)
          (Fin.cast_rev i hr.symm).symm).trans (signDetectingWeight_cast s j b hr i.rev).symm))
    exact ⟨τ, ht, hA, hR, hDetect hA τ (by rw [hrow']; exact ht)
      (centralDual_reflectedSigns hR.residualSigns)⟩

/-- The two oriented conclusions on the specified factor of a proper cut. -/
def Proposition45CutDetection {W : Type} [AddCommGroup W] [Module ℂ W]
    (Y : HarishChandraAction (originalSymplecticCartanPair r) W)
    (δ₀ : CompactType (compactSymplecticCoordinateAlgebra r)) (s j b : ℕ) :
    (reflected : Bool) →
      MovingSignInitialQuotient (if reflected then (centralDualHarishChandraAction r Y).toGKModule else Y.toGKModule) →
      Prop
  | false, start => ∃ τ : CompactType (compactSymplecticCoordinateAlgebra r),
    (Dᵣ).IsHighestWeight τ (ωᵣ (fun i ↦ (signDetectingWeight s j b i : ℂ))) ∧
    Proposition45Detection μ H (centralWeight μ) (signDetectingWeight s j b) Y.toGKModule δ₀ τ start
  | true, start => ∃ τ : CompactType (compactSymplecticCoordinateAlgebra r),
    (Dᵣ).IsHighestWeight τ (ωᵣ (fun i ↦ (dualWeight (signDetectingWeight s j b) i : ℂ))) ∧
    Proposition45Detection μ H (dualWeight (centralWeight μ)) (signDetectingWeight s j b)
      (centralDualHarishChandraAction r Y).toGKModule (centralDualCompactType δ₀) (centralDualCompactType τ) start

/-- All the exterior factors are fixed. The chosen datum is on the
actual central factor, in its direct or reflected orientation. -/
def Proposition45ForCentralCut (hc : c ≠ 0) : Prop :=
  ∀ (hf : signedContent μ ≠ 0)
    (S : CentralContentSelectedFactors μ hμ hc ((I_c hc).selectedLevi (h23 n)))
    (L : CentralCutLowestProduct μ hμ hc δ hX hδ hwt (h23 n) S),
    let Y := zeroGradeHarishChandraAction d₀ hd₀ S.W S.W_harishChandra
    let δ₀ := zeroGradeCompactType d₀ hd₀ L.central
    let hY := zeroGradeHarishChandraAction_irreducible d₀ hd₀ S.W S.W_harishChandra S.W_irreducible
    let Y' := centralDualHarishChandraAction r Y
    let δ' := centralDualCompactType δ₀
    ∀ {s j b : ℕ}, 0 < j → ∀ (hlen : 2 * s + j + b = r) (reflected : Bool)
      (start : MovingSignInitialQuotient (if reflected then Y'.toGKModule else Y.toGKModule)),
      (match reflected, start with
        | false, start =>
          ∃ hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
            CentralMovingSignInitialDatum η hη hlen hform Y (h23 r) δ₀ hY
              L.lowestCentral L.highestCentral (zeroFactorFullParameter c (Ψ hf)) h start
        | true, start =>
          ∃ hform : ∀ i, dualWeight η i =
              if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
            ∃ reflectedParameter, Y'.HasInfinitesimalCharacter
                ((originalLowestPositiveCartan r (dualWeight η) (dualWeight_antitone η hη)).centralCharacter reflectedParameter) ∧
              CentralMovingSignInitialDatum (dualWeight η) (dualWeight_antitone η hη) hlen hform Y' (h23 r) δ'
                (centralDualHarishChandraAction_irreducible r Y hY) (centralDualHC_lowest r Y δ₀ L.lowestCentral)
                (centralDualCompact_highest_integral r δ₀ η L.highestCentral) reflectedParameter h start) →
      Proposition45CutDetection μ X H Y δ₀ s j b reflected start

set_option maxHeartbeats 2400000 in
include hH hpos Λ hΛ hΛreal hℓ hwidth hgap hu hpacket in
private theorem proposition45_for_central_cut
    (h44 : Lemma44Statement) (hc : c ≠ 0) :
    Proposition45ForCentralCut μ hμ X δ hX hδ hwt h23 H hc (h := h) := by
  intro hf S L Y δ₀ hY Y' δ' s j b hj hlen reflected start hdata
  let Zf := Z_f hf
  have hlow := proposition45_half_bound μ hμ X δ hX hδ hwt h23 hpacket
    hf (hu hf) H hH hpos Λ hΛ hΛreal hℓ hwidth hgap
  obtain ⟨σ, hσ⟩ := exists_signDetectingCompactType hj hlen
  unfold Proposition45CutDetection
  cases reflected with
  | false =>
    obtain ⟨hform, hinit⟩ := hdata
    exact ⟨σ, hσ, proposition45_moving_sign_actual_central_cut μ hμ hf hc δ hX hδ hwt (h23 (Nat.succ m))
      S L h44 (hpacket (Nat.succ m)) (h23 r) H hH Zf hj hlen hform σ hσ Λ hΛ hΛreal hℓ hwidth hgap hlow hinit⟩
  | true =>
    obtain ⟨hform, reflectedParameter, «hλ», hinit⟩ := hdata
    let τ := centralDualCompactType σ
    have hτ := centralDualCompact_highest_integral r σ (signDetectingWeight s j b) hσ
    exact ⟨τ, hτ, proposition45_moving_sign_actual_reflected_cut μ hμ hf hc δ hX hδ hwt (h23 (Nat.succ m))
      S L h44 (hpacket (Nat.succ m)) (h23 r) (hpacket r) H hH Zf hj hlen hform τ hτ Λ hΛ hΛreal
      hℓ hwidth hgap reflectedParameter «hλ» hinit hlow⟩

/-- The whole-module case chooses the oriented normal form and its
ordinary quotient. If the chosen sign set meets the moving lines, the
detecting type and its deformation exist. -/
def Proposition45WholeConclusion : Prop :=
  ∃ (s j b : ℕ) (hlen : 2 * s + j + b = n),
    ((∃ hform : ∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
      CentralMovingSignChoice μ hμ hlen hform X h (Proposition45WholeDetection μ X δ H s j b false)) ∨
    (∃ hform : ∀ i, μᵈ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
      CentralMovingSignChoice μᵈ hμᵈ hlen hform Xᵈ h (Proposition45WholeDetection μ X δ H s j b true)))

/-- The proper-cut case chooses the two actual factors of the
selected Levi module and its product lowest type before choosing
the oriented ordinary quotient of its central factor. -/
def Proposition45CentralCutConclusion (hc : c ≠ 0) : Prop :=
  ∃ (S : CentralContentSelectedFactors μ hμ hc ((I_c hc).selectedLevi (h23 n)))
    (L : CentralCutLowestProduct μ hμ hc δ hX hδ hwt (h23 n) S),
    let Y := zeroGradeHarishChandraAction d₀ hd₀ S.W S.W_harishChandra
    let δ₀ := zeroGradeCompactType d₀ hd₀ L.central
    ∃ (s j b : ℕ) (hlen : 2 * s + j + b = r),
      ((∃ hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
        CentralMovingSignChoice η hη hlen hform Y h (Proposition45CutDetection μ X H Y δ₀ s j b false)) ∨
      (∃ hform : ∀ i, dualWeight η i =
          if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
        CentralMovingSignChoice (dualWeight η) (dualWeight_antitone η hη) hlen hform
          (centralDualHarishChandraAction r Y) h (Proposition45CutDetection μ X H Y δ₀ s j b true)))

/-- A moving sign in either normalized ordinary datum supplies a sign
line and hence strictly positive sign count. -/
private theorem centralMovingSignInitialDatum_sign_count
    {rank s j b : ℕ} (weight : Fin rank → ℤ) (weightAntitone : Antitone weight) (hlen : 2 * s + j + b = rank)
    (hform : ∀ i, weight i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    {W : Type} [AddCommGroup W] [Module ℂ W] (Y : HarishChandraAction (originalSymplecticCartanPair rank) W)
    (h23 : Theorem23Statement (originalSymplecticCartanPair rank))
    (δ : CompactType (compactSymplecticCoordinateAlgebra rank)) (hY : Y.IsIrreducible)
    (hδ : (originalNativeCompactWeightData rank).IsLowest Y.compactAction δ)
    (hwt : (originalNativeCompactWeightData rank).IsHighestWeight δ
      (originalNativeCompactWeight rank (fun i ↦ (weight i : ℂ))))
    (ψ : Module.Dual ℂ (originalNativeFullCartan rank)) (h : ℝ)
    {start : MovingSignInitialQuotient Y.toGKModule}
    (hinit : CentralMovingSignInitialDatum weight weightAntitone hlen hform Y h23 δ hY hδ hwt ψ h start) :
    0 < j := by
  unfold CentralMovingSignInitialDatum at hinit
  by_cases hp : 0 < s
  · rw [dif_pos hp] at hinit
    obtain ⟨_, _, S, _, _, hcard, _, _, _, _, _, _, ⟨i, _, hi⟩, _⟩ := hinit
    rw [← hcard]
    exact Finset.card_pos.mpr ⟨i, hi⟩
  · rw [dif_neg hp] at hinit
    obtain ⟨S, _, _, _, _, _, _, i, _, hi⟩ := hinit
    rw [← S.prop]
    exact Finset.card_pos.mpr ⟨i, hi⟩

omit h23 in
include hH hpos Λ hΛ hΛreal hℓ hwidth hgap hpacket in
/-- Proposition 4.5. The quotient and the relevant compact types are
constructed from the earlier results. The sign hypothesis is tested
at the nonnegative parameter of the chosen ordinary quotient. -/
theorem original_proposition45
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (hU : ∀ (content : Fin n → ℝ) (a : ℝ) (ha : 0 < a),
      (∃ i, |content i| = a) → ContentLevelUnitaryTheorems content a ha)
    (_hno : ¬ X.HasProperWeaklyGoodRangeRealization)
    (_hocc : h ∈ coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis n) Λ) :
    (c = 0 → Proposition45WholeConclusion μ hμ X δ H (h := h)) ∧
    (∀ hc : c ≠ 0, Proposition45CentralCutConclusion μ hμ X δ hX hδ hwt
      symplecticTheorem23 H hc (h := h)) := by
  let h23 := symplecticTheorem23
  have h44 := original_lemma44 hSRV
  have hunitary (hf : signedContent μ ≠ 0) :
      @Proposition43UnitaryInputs (Nat.succ m) μ hμ V addV moduleV X δ hX hδ hwt (h23 n) hf :=
    proposition43UnitaryInputs_of_classification n μ hμ X δ hX hδ hwt (h23 n) hf hU Λ hΛ hΛreal
  obtain ⟨⟨s, j, b, ν, hν, _, hlen, hnormal, _⟩, _, _⟩ := h44 n μ hμ
  constructor
  · intro hc
    let hr := proposition45_whole_rank μ hc
    have hlen' := hlen.trans hr
    have hdetect : Proposition45ForWhole μ hμ X δ hX hδ hwt h23 H Λ (h := h) :=
      proposition45_whole_detection μ hμ X δ hX hδ hwt h23 hpacket H hH hpos Λ hΛ hΛreal
        hℓ hwidth hgap hunitary h44 hc
    unfold Proposition45WholeConclusion
    refine ⟨s, j, b, hlen', ?_⟩
    rcases hν with hν | hν
    · have hform (i : Fin n) : μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
        simpa only [hν, proposition45_whole_central μ hc, Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast]
          using hnormal (Fin.cast hr.symm i)
      refine Or.inl ⟨hform, centralMovingSignChoice_of_classification μ hμ hlen' hform hSRV
        X (h23 n) δ hX hδ hwt Λ hΛ hΛreal h _ ?_⟩
      intro start hinit
      have hj := centralMovingSignInitialDatum_sign_count μ hμ hlen' hform X (h23 n) δ hX hδ hwt Λ h hinit
      exact hdetect hj hlen' false start ⟨hform, hinit⟩
    · have hform (i : Fin n) : μᵈ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
        have he : Fin.cast hr (Fin.cast hr.symm i).rev = i.rev := by
          simpa only [Fin.cast_cast, Fin.cast_eq_self] using Fin.cast_rev (Fin.cast hr.symm i) hr
        simpa only [hν, dualWeight, proposition45_whole_central μ hc, he, Fin.val_cast]
          using hnormal (Fin.cast hr.symm i)
      obtain ⟨reflectedParameter, «hλ», «hλreal», _⟩ :=
        centralDualHC_real_parameter μ hμ X Λ hΛ hΛreal
      refine Or.inr ⟨hform, centralMovingSignChoice_of_classification μᵈ hμᵈ hlen' hform hSRV
        Xᵈ (h23 n) δᵈ hXᵈ hδᵈ hwtᵈ reflectedParameter «hλ» «hλreal» h _ ?_⟩
      intro start hinit
      have hj := centralMovingSignInitialDatum_sign_count μᵈ hμᵈ hlen' hform
        Xᵈ (h23 n) δᵈ hXᵈ hδᵈ hwtᵈ reflectedParameter h hinit
      exact hdetect hj hlen' true start ⟨hform, reflectedParameter, «hλ», hinit⟩
  · intro hc
    let I := I_c hc
    let Z := I.selectedLevi (h23 n)
    obtain ⟨F, hF⟩ := (BottomLayerInput.selectedLevi_hermiticity I (h23 n)).mp ⟨H, hH⟩
    obtain ⟨S⟩ := centralContentSelectedFactors_exist μ hμ hc Z F hF
    obtain ⟨L⟩ := centralCutLowestProduct_exists μ hμ hc δ hX hδ hwt (h23 n) S
    let Y := zeroGradeHarishChandraAction d₀ hd₀ S.W S.W_harishChandra
    let δ₀ := zeroGradeCompactType d₀ hd₀ L.central
    let hY := zeroGradeHarishChandraAction_irreducible d₀ hd₀ S.W S.W_harishChandra S.W_irreducible
    have hf : signedContent μ ≠ 0 := by
      intro hz
      apply hc
      funext i
      norm_num [Function.comp_apply, congrFun hz i, centralContentValue]
    let Zf := BottomLayerInput.selectedLevi (I_f hf) (h23 n)
    let ψ := zeroFactorFullParameter c (Zf.parameter + (originalContentParabolic n μ hμ hf).rhoU)
    obtain ⟨hψ, hψreal⟩ := centralContentSelectedFactor_real_character μ hμ hf hc
      Z S (hpacket n) δ hX hδ hwt Zf Λ hΛ hΛreal
    have hdetect := proposition45_for_central_cut μ hμ X δ hX hδ hwt h23 hpacket H hH hpos
      Λ hΛ hΛreal hℓ hwidth hgap hunitary h44 hc
    let hr := centralContentValue_zero_card μ
    have hlen' := hlen.trans hr.symm
    unfold Proposition45CentralCutConclusion
    refine ⟨S, L, s, j, b, hlen', ?_⟩
    rcases hν with hν | hν
    · have hform (i : Fin r) : η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
        simpa only [hν, centralContentFactorWeight, Function.comp_apply, Fin.val_cast]
          using hnormal (Fin.cast hr i)
      refine Or.inl ⟨hform, centralMovingSignChoice_of_classification η hη hlen' hform hSRV
        Y (h23 r) δ₀ hY L.lowestCentral L.highestCentral ψ hψ hψreal h _ ?_⟩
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
      let Y' := centralDualHarishChandraAction r Y
      let δ' := centralDualCompactType δ₀
      let hY' := centralDualHarishChandraAction_irreducible r Y hY
      let hlow := centralDualHC_lowest r Y δ₀ L.lowestCentral
      let hwt' := centralDualCompact_highest_integral r δ₀ η L.highestCentral
      obtain ⟨reflectedParameter, «hλ», «hλreal», _⟩ :=
        centralDualHC_real_parameter η hη Y ψ hψ hψreal
      refine Or.inr ⟨hform, centralMovingSignChoice_of_classification η' hη' hlen' hform hSRV
        Y' (h23 r) δ' hY' hlow hwt' reflectedParameter «hλ» «hλreal» h _ ?_⟩
      intro start hinit
      have hj := centralMovingSignInitialDatum_sign_count η' hη' hlen' hform
        Y' (h23 r) δ' hY' hlow hwt' reflectedParameter h hinit
      exact hdetect hf S L hj hlen' true start ⟨hform, reflectedParameter, «hλ», hinit⟩

end Proposition45

end ClassicalFPP.SectionFour
