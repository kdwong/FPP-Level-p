import ClassicalFPP.SectionFourProposition45QuotientTransport
import ClassicalFPP.SectionFourProposition45LineConclusion

/-! The moving sign deformation for a principal series with no discrete planes. -/

noncomputable section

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

section Lines

set_option cleanup.letToHave false
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable {m j b : ℕ}
local notation "r" => m + 1
local notation "P₀" => originalSymplecticCartanPair r
local notation "N" => originalZeroFinePrincipalData r
open scoped CategoryTheory.MonObj in
set_option maxHeartbeats 1000000 in
/-- Proposition 4.5 on the prescribed line-only quotient. -/
theorem moving_sign_lines_prescribed_quotient
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hlen : r = j + b) (S : Set.powersetCard (Fin r) j)
    (ν : Module.Dual ℂ (Fin r → ℂ)) (hν : OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν)
    (hreal : ∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0)
    {Y : Representations.{0} (P₀).pairCoordinates}
    (hY : Y.IsIrreducible)
    (q : (originalZeroFinePrincipalData r).principal (centralSubsetSignModule S.val) ν ⟶ Y) (hqs : Function.Surjective (Representations.linearMap q))
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hδLowest : (originalNativeCompactWeightData r).IsLowest Y.coaction δ)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ))))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight 0 j b i : ℂ))))
    (ℓ h : ℝ) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h)
    (hfixed : ∀ i, let x := (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
      0 ≤ x ∧ (x ≤ ℓ ∨ h ≤ x))
    (hmoving : ∃ i ∈ zeroSignRayLines ν h, i ∈ S.val) :
    ∃ (q₀ : zeroSignOrdinaryRay S ν h 0 ⟶ Y),
      (∃ e : (originalZeroFinePrincipalData r).principal (centralSubsetSignModule S.val) ν ≅ zeroSignOrdinaryRay S ν h 0,
        e.hom ≫ q₀ = q) ∧
      Function.Surjective (Representations.linearMap q₀) ∧
      MovingSignRayConclusion (fun v ↦ zeroSignOrdinaryRay S ν h v.val)
        (fun v ↦ zeroSignOppositeOrdinaryRay S ν h v.val) Y q₀ δ τ := by
  let S_pos := fun v : SignDeformationRay ↦ zeroSignOrdinaryRay S ν h v.val
  let S_neg := fun v : SignDeformationRay ↦ zeroSignOppositeOrdinaryRay S ν h v.val
  exact prescribedQuotient_transport (eqToIso (zeroSignOrdinaryRay_zero S ν h)).symm q hqs
    (fun q₀ ↦ MovingSignRayConclusion S_pos S_neg Y q₀ δ τ)
    (fun q₀ hq₀ ↦ moving_sign_lines_conclusion_for_quotient
      (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) hlen S ν hν hreal hY δ τ hδLowest hδ hτ
      ℓ h hℓ hgap hfixed hmoving q₀ hq₀)

end Lines

end ClassicalFPP.SectionFour
