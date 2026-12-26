import ClassicalFPP.SectionFourZeroSignPrincipalDetection
import ClassicalFPP.SectionFourLemma44Statement

/-! Lowest multiplicity and moving sign detection without discrete planes. -/

noncomputable section

-- Retain shared dependent types in the parameterized compact actions.
set_option cleanup.letToHave false

open Module Representation WithConv ClassicalFPP.RationalComodule
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3500000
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

/-- In the absence of planes, the multiplicity and detection statements
hold for the specified sign character of the ordinary principal series. -/
theorem zeroSign_deformationDetection_of_prescribed_sign
    (hlen : r = j + b) (S : Set.powersetCard (Fin r) j) (δ τ : CompactType A₀)
    (hδ : (W).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ))))
    (hτ : (W).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight 0 j b i : ℂ)))) :
    (∀ w : Module.Dual ℂ V₀,
      let X := (N).principal (centralSubsetSignModule S.val) w
      letI := δ.action
      letI := X.coaction
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) X.V) = 1) ∧
    ∀ (D : Finset (Fin r)), (∃ q ∈ D, q ∈ S.val) →
      ∃ d : RationalRepresentation A₀ M,
        (∃ F : letI := (P).adjoint; letI := d; letI := (W).noncompact.instComodule
          Hom ℂ A M (W).noncompact, F.toLinearMap = symplecticNativeLower (C) (W)) ∧
        ∃ f : ∀ w : Module.Dual ℂ V₀, letI := δ.action
            letI := ((N).principal (centralSubsetSignModule S.val) w).coaction
            Hom ℂ A (Fin δ.dim → ℂ) ((N).principal (centralSubsetSignModule S.val) w).V,
          (∀ w, f w ≠ 0) ∧
          ∀ (w : Module.Dual ℂ V₀) (v : ℂ), v ≠ 0 →
            let w' := w + v • zeroMovingLineDirection D
            let ρ := (pointRepresentation (B := A) d).tprod (pointRepresentation (B := A) δ.action)
            ∃ x : isotypic (K := K₀) (pointRepresentation (B := A) τ.action) ρ,
              (zeroSignEvaluatedLowerAction δ.action S w' (f w') -
                zeroSignEvaluatedLowerAction δ.action S w (f w)) x.val ≠ 0 := by
  constructor
  · have hj : j ≤ n + 1 := by omega
    exact fun w ↦ zeroExterior_principalHom_finrank_eq_one (n := n) hj δ hδ S w
  · intro D ⟨q, hqD, hqS⟩
    exact zeroSignPrincipal_evaluated_action_detects (n := n) (k := j) (b := b)
      δ τ hlen hδ hτ S D q hqD hqS

/-- For the zero-plane datum of Lemma 4.4, the original prescribed
quotient has a realization whose ordinary principal-series family has
lowest multiplicity one and detects every moving set meeting the sign
lines. -/
theorem zeroSign_deformationDetection_of_principalInducingDatum
    {Y₀ : Type} [AddCommGroup Y₀] [Module ℂ Y₀]
    (Y : HarishChandraAction (P) Y₀) (hlen : r = j + b)
    (hdatum : ∃ (S : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ V₀),
      OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν ∧
      (∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) ∧
      OrdinaryInduction.ComparisonData.IsPrescribedQuotient Y.toGKModule
        ((N).principal (centralSubsetSignModule S.val) ν))
    (δ τ : CompactType A₀)
    (hδ : (W).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ))))
    (hτ : (W).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight 0 j b i : ℂ)))) :
    ∃ (S : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ V₀),
      OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν ∧
      (∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) ∧
      OrdinaryInduction.ComparisonData.IsPrescribedQuotient Y.toGKModule
        ((N).principal (centralSubsetSignModule S.val) ν) ∧
      (∀ w : Module.Dual ℂ V₀,
        let X := (N).principal (centralSubsetSignModule S.val) w
        letI := δ.action
        letI := X.coaction
        Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) X.V) = 1) ∧
      ∀ (D : Finset (Fin r)), (∃ q ∈ D, q ∈ S.val) →
        ∃ d : RationalRepresentation A₀ M,
          (∃ F : letI := (P).adjoint; letI := d; letI := (W).noncompact.instComodule
            Hom ℂ A M (W).noncompact, F.toLinearMap = symplecticNativeLower (C) (W)) ∧
          ∃ f : ∀ w : Module.Dual ℂ V₀, letI := δ.action
              letI := ((N).principal (centralSubsetSignModule S.val) w).coaction
              Hom ℂ A (Fin δ.dim → ℂ) ((N).principal (centralSubsetSignModule S.val) w).V,
            (∀ w, f w ≠ 0) ∧
            ∀ (w : Module.Dual ℂ V₀) (v : ℂ), v ≠ 0 →
              let w' := w + v • zeroMovingLineDirection D
              let ρ := (pointRepresentation (B := A) d).tprod (pointRepresentation (B := A) δ.action)
              ∃ x : isotypic (K := K₀) (pointRepresentation (B := A) τ.action) ρ,
                (zeroSignEvaluatedLowerAction δ.action S w' (f w') -
                  zeroSignEvaluatedLowerAction δ.action S w (f w)) x.val ≠ 0 := by
  obtain ⟨S, ν, hν, hreal, hquot⟩ := hdatum
  obtain ⟨hm, hdet⟩ := zeroSign_deformationDetection_of_prescribed_sign hlen S δ τ hδ hτ
  exact ⟨S, ν, hν, hreal, hquot, hm, hdet⟩

end ClassicalFPP.SectionFour
