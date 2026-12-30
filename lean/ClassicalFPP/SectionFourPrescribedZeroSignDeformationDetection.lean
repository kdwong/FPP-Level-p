import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourZeroSignPrincipalDetection
import ClassicalFPP.SectionFourLemma44Statement

/-! Lowest multiplicity and moving sign detection without discrete planes. -/

noncomputable section
open Langlands.HarishChandra

-- Retain shared dependent types in the parameterized compact actions.
set_option cleanup.letToHave false

open Module Representation WithConv ClassicalFPP.RationalComodule
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 605000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification
private local instance (r : ℕ) : Module.Finite ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  inferInstance

variable {n j b : ℕ}
local notation "r" => n + 1
local notation "A₀" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "P" => originalSymplecticCartanPair r
local notation "W" => originalNativeCompactWeightData r
local notation "C" => originalNativeSymplecticMatrixCoordinates r
local notation "N" => originalZeroFinePrincipalData r
local notation "V₀" => Fin r → ℂ
local notation "M" => symmetricMatrices (Fin r)
local notation "K₀" => WithConv (A →ₐ[ℂ] ℂ)

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option allowUnsafeReducibility true in
attribute [local reducible] zeroPrincipalCompactCoaction OrdinaryInduction.ZeroFinePrincipalData.principal
open private ZeroSignFamily zeroSignFamilyDetects HasComoduleLinearMap from
  ClassicalFPP.SectionFourZeroSignPrincipalDetection

local notation "κ₀" => zeroPrincipalCompactCoaction («r» := n + 1) (T := zeroSignCartanPair (n + 1)) (N)

private theorem multiplicity_on_sign_lines (hj : j ≤ n + 1)
    (S : Set.powersetCard (Fin r) j) (δ : CompactType A₀)
    (hδ : (W).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ)))) :
    ∀ w : Module.Dual ℂ V₀,
      Module.finrank ℂ (homSpace δ.action ((N).principal (centralSubsetSignModule S.val) w).coaction) = 1 :=
  fun w ↦ zeroExterior_principalHom_finrank_eq_one (n := n) (k := j) hj δ hδ S w

/-- In the absence of planes, the multiplicity and detection statements
hold for the specified sign character of the ordinary principal series. -/
theorem zeroSign_deformationDetection_of_prescribed_sign
    (hlen : r = j + b) (S : Set.powersetCard (Fin r) j) (δ τ : CompactType A₀)
    (hδ : (W).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ))))
    (hτ : (W).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight 0 j b i : ℂ)))) :
    (∀ w : Module.Dual ℂ V₀,
      Module.finrank ℂ (homSpace δ.action ((N).principal (centralSubsetSignModule S.val) w).coaction) = 1) ∧
    ∀ (D : Finset (Fin r)), (∃ q ∈ D, q ∈ S.val) →
      ∃ d : RationalRepresentation A₀ M,
        (letI := (P).adjoint
         HasComoduleLinearMap (B := A) (U := M) (V := (W).noncompact)
           d (W).noncompact.instComodule (symplecticNativeLower (C) (W))) ∧
        ∃ f : ZeroSignFamily δ S,
          (∀ w, f w ≠ 0) ∧ zeroSignFamilyDetects δ τ S D d f := by
  have hj : j ≤ n + 1 := hlen.symm ▸ Nat.le_add_right j b
  exact ⟨multiplicity_on_sign_lines hj S δ hδ,
    fun D hex ↦ hex.elim fun q hq ↦
      zeroSignPrincipal_evaluated_action_detects (n := n) (k := j) (b := b)
        δ τ hlen hδ hτ S D q hq.1 hq.2⟩

/-- For the zero-plane datum of Lemma 4.4, the original prescribed
quotient has a realization whose ordinary principal-series family has
lowest multiplicity one and detects every moving set meeting the sign
lines. -/
theorem zeroSign_deformationDetection_of_principalInducingDatum

    (Y : HC.{0} (splitSymplecticPresentation r).pair) (hlen : r = j + b)
    (hdatum : ∃ (S : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ V₀),
      OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν ∧
      (∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) ∧
      OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
        ((N).principal (centralSubsetSignModule S.val) ν))
    (δ τ : CompactType A₀)
    (hδ : (W).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ))))
    (hτ : (W).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight 0 j b i : ℂ)))) :
    ∃ (S : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ V₀),
      OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν ∧
      (∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) ∧
      OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
        ((N).principal (centralSubsetSignModule S.val) ν) ∧
      (∀ w : Module.Dual ℂ V₀,
        Module.finrank ℂ (homSpace δ.action ((N).principal (centralSubsetSignModule S.val) w).coaction) = 1) ∧
      ∀ (D : Finset (Fin r)), (∃ q ∈ D, q ∈ S.val) →
        ∃ d : RationalRepresentation A₀ M,
          (letI := (P).adjoint
         HasComoduleLinearMap (B := A) (U := M) (V := (W).noncompact)
           d (W).noncompact.instComodule (symplecticNativeLower (C) (W))) ∧
        ∃ f : ZeroSignFamily δ S,
          (∀ w, f w ≠ 0) ∧ zeroSignFamilyDetects δ τ S D d f := by
  refine hdatum.elim fun S hS ↦ hS.elim fun ν hν ↦ ?_
  exact ⟨S, ν, hν.1, hν.2.1, hν.2.2,
    zeroSign_deformationDetection_of_prescribed_sign hlen S δ τ hδ hτ⟩

end ClassicalFPP.SectionFour
