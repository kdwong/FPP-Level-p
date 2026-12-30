import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.CanonicalRange
import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.Symplectic.Form
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SectionFourLemma44Theorem
import ClassicalFPP.SectionFourProposition45CentralDatum
import ClassicalFPP.SectionFourProposition45LineRay
import ClassicalFPP.SectionFourCentralOrdinaryNormalizedFlag
import ClassicalFPP.SectionFourOrdinaryPlaneChamberCharacter
import ClassicalFPP.SectionFourCentralCutSignTransfer
import ClassicalFPP.SectionFourCentralDualSpectrum
import ClassicalFPP.SectionFourCentralDualLeviCharacter
import ClassicalFPP.SectionFourCentralDualCompactPacket
import ClassicalFPP.SectionFourProposition43Theorem

/-! The real parameter and the half bound after duality in Proposition 4.5. -/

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

/-- A real infinitesimal character of a Harish-Chandra module gives a
real character of its dual with the same absolute spectrum. -/
theorem centralDualHC_real_parameter {r : ℕ} (η : Fin r → ℤ) (hη : Antitone η)

    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (ψ : Module.Dual ℂ (originalNativeFullCartan r))
    (hψ : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r η hη).centralCharacter ψ))
    (hreal : ∀ i, ((originalNativeFullWeightBasis r).repr ψ i).im = 0) :
    ∃ χ : Module.Dual ℂ (originalNativeFullCartan r),
      HasInfinitesimalCharacter (centralDualObject r Y).obj.lieAction
        ((originalLowestPositiveCartan r (dualWeight η) (dualWeight_antitone η hη)).centralCharacter χ) ∧
      (∀ i, ((originalNativeFullWeightBasis r).repr χ i).im = 0) ∧
      coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) χ =
        coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) ψ := by
  let C := originalLowestPositiveCartan r η hη
  let C' := originalLowestPositiveCartan r (dualWeight η) (dualWeight_antitone η hη)
  exact centralDual_nativeSpectrum r (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
    C.positiveElement C'.positiveElement C.regular C'.regular ψ hψ hreal

/-- The Weyl orbit of the reflected parameter has the same multiset of
absolute coordinates. Thus reflection preserves the prescribed spectral gap. -/
private lemma centralDual_preserves_real_gap {r : ℕ} (η : Fin r → ℤ) (hη : Antitone η)

    (Y : HC.{0} (splitSymplecticPresentation r).pair) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (ψ : Module.Dual ℂ (originalNativeFullCartan r))
    (hψ : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r η hη).centralCharacter ψ))
    (hreal : ∀ i, ((originalNativeFullWeightBasis r).repr ψ i).im = 0)
    {ℓ h : ℝ} (hgap : ∀ i, |((originalNativeFullWeightBasis r).repr ψ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis r).repr ψ i).re|)
    (φ : Module.Dual ℂ (originalNativeFullCartan r))
    (hφ : HasInfinitesimalCharacter (centralDualObject r Y).obj.lieAction
      ((originalLowestPositiveCartan r (dualWeight η) (dualWeight_antitone η hη)).centralCharacter φ)) :
    (∀ i, ((originalNativeFullWeightBasis r).repr φ i).im = 0) ∧
    (∀ i, |((originalNativeFullWeightBasis r).repr φ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis r).repr φ i).re|) := by
  let C' := originalLowestPositiveCartan r (dualWeight η) (dualWeight_antitone η hη)
  have hd := centralDualHC_real_parameter η hη Y ψ hψ hreal
  obtain ⟨χ, hχ, hr, hs⟩ := hd
  let : Nontrivial Y.obj.V := hY.1
  obtain ⟨v, hv⟩ := exists_ne (0 : Y.obj.V)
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
theorem centralDualHC_lowest (t : ℕ)
    (M : HC.{0} (splitSymplecticPresentation t).pair)
    (κ : CompactType (compactSymplecticCoordinateAlgebra t))
    (hκ : (originalNativeCompactWeightData t).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation t) M).coaction κ) :
    (originalNativeCompactWeightData t).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation t) (centralDualObject t M)).coaction
      (centralDualCompactType κ) := by
  rw [centralDualObject_coaction]
  exact centralDualCompact_lowest t (ABPTV.inCoordinates (splitSymplecticPresentation t) M).coaction κ hκ

set_option maxHeartbeats 900000 in
/-- Transfer the restored half-content estimate to the dual selected Levi.
The parameter and its estimate refer to the same original inducing module. -/
theorem dual_half_bound_of_selected_character
    {r s j b : ℕ} (η : Fin r → ℤ) (hη : Antitone η)
    (hlen : 2 * s + j + b = r)
    (hform : ∀ i, dualWeight η i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hδ : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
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
      (centralDualObject r Y) h23 (centralDualCompactType δ)
      (centralDualObject_irreducible r Y hY) (centralDualHC_lowest r Y δ hδ)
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
  exact centralDualFine_selected_half_bound r η hη hf hf' h23 Y δ hY hδ hwt ξ ℓ hlow
    (centralDualFine_compactPacket r η hη hf hf' Y Z)
    (centralDualFine_restored_character r η hη hf hf' ch Z.inducing ξ hχ)


end ClassicalFPP.SectionFour
