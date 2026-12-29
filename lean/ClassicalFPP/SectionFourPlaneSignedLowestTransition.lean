import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneSignedHarishChandra
import ClassicalFPP.SectionFourPlaneSignedJointAction
import ClassicalFPP.SectionFourPlaneLowestCircleTransition

/-!
# The signed lowest-circle real-plane transition

The determinant twist preserves the Harish--Chandra condition, joint
irreducibility, and all circle weights. The original lowest-circle
transition therefore applies to compact induction from the signed
orthogonal-plane fibre, with both compact multiplicities and the same
uniform transition coefficient.
-/

noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance signedLowestReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance signedLowestTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

variable {U D : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]
  (ρ : Representation ℂ planeOriginalPlaneCompact D)
  (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
    planeOriginalPlaneCompact.subtype ρ
    ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
  [IsSimpleModule (jointActionAlgebra ρ ((planeUntwistedAction (D := D)).comp
    (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D]
  (τ : Representation ℂ planeCompactGroup U)
  (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
  [Representation.IsIrreducible τ]
  (m : ℕ)

local notation "ρₘ" => planeSignedFibreRepresentation ρ m
local notation "hₘ" => planeSignedFibre_compactCompatibility ρ (planeUntwistedAction (D := D)) m h
local notation "πₘ" => planeOriginalSpecialOrthogonalInduction ρₘ
local notation "Wₘ" => planeOriginalCompactInducedSpace ρₘ
local notation "εₘ" => planeOriginalCompactEvaluation ρₘ
local notation "Γ₊ₘ" => planeNormalizedMatrixAction ρₘ (planeUntwistedAction (D := D)) hₘ
local notation "Γ₋ₘ" => planeOppositeNormalizedMatrixAction ρₘ (planeUntwistedAction (D := D)) hₘ

/-- The real-plane transition for every determinant-sign parity, with
source and target chosen before both complex parameters. -/
theorem real_plane_exchange_lowest_circle_signed :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    ∀ (k : ℕ) (hk : 2 ≤ k) (v : U)
      (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
      (hlow : HasLowestPlaneCircleWeight (D := D) k),
    ∃ (T : τ.IntertwiningMap πₘ)
      (j : (planeTargetRepresentation τ hτ (planeCompactDifferential_real τ hτ) k v).IntertwiningMap πₘ),
      Module.finrank ℂ (τ.IntertwiningMap πₘ) = 1 ∧
      Module.finrank ℂ ((planeTargetRepresentation τ hτ
        (planeCompactDifferential_real τ hτ) k v).IntertwiningMap πₘ) = 1 ∧
      T ≠ 0 ∧ εₘ (T v) ≠ 0 ∧ j ≠ 0 ∧
      (∀ z, εₘ (j z) = detectionEvaluation ((εₘ).comp T.toLinearMap) z.val) ∧
      ∀ (x t : ℂ) (A : Wₘ →ₗ[ℂ] Wₘ),
        (∀ Y, A.comp (Γ₊ₘ x t Y) = (Γ₋ₘ x t Y).comp A) →
        A.comp T.toLinearMap = T.toLinearMap →
        x - t + ((k : ℂ) + 1) / 2 ≠ 0 →
        A.comp j.toLinearMap =
          ((x - t - ((k : ℂ) + 1) / 2) / (x - t + ((k : ℂ) + 1) / 2)) • j.toLinearMap := by
  let _ : IsSimpleModule (jointActionAlgebra ρₘ
    ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D :=
    planeSignedFibre_joint_irreducible ρ _ m
  exact real_plane_exchange_lowest_circle ρₘ hₘ τ hτ

private theorem planeMultiplicity_endomorphism_eq_smul
    {M : Type*} [AddCommGroup M] [Module ℂ M] (hd : Module.finrank ℂ M = 1)
    (f : M →ₗ[ℂ] M) (v : M) (hv : v ≠ 0) (c : ℂ) (h : f v = c • v) :
    f = c • LinearMap.id := by
  obtain ⟨d, hf, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd f
  have h' := LinearMap.congr_fun hf v
  change f v = d • v at h'
  have hz : (d - c) • v = 0 := by rw [sub_smul, ← h', h, sub_self]
  rw [sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hv)] at hf
  exact hf


/-- The opposite-parabolic operator normalized on the lowest type acts
by the transition scalar on the full next compact multiplicity space. -/
theorem real_plane_exchange_lowest_circle_signed_multiplicity
    (k : ℕ) (hk : 2 ≤ k) (v : U)
    (P : letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
         letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
         compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
    (hlow : HasLowestPlaneCircleWeight (D := D) k) :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    let τ' := planeTargetRepresentation τ hτ (planeCompactDifferential_real τ hτ) k v
    ∃ T : τ.IntertwiningMap πₘ, T ≠ 0 ∧
      ∀ (x t : ℂ) (A : IntertwiningMap πₘ πₘ),
        (∀ Y, A.toLinearMap.comp (Γ₊ₘ x t Y) = (Γ₋ₘ x t Y).comp A.toLinearMap) →
        A.comp T = T → x - t + ((k : ℂ) + 1) / 2 ≠ 0 →
        IntertwiningMap.llcomp τ πₘ πₘ A = LinearMap.id ∧
        IntertwiningMap.llcomp τ' πₘ πₘ A =
          ((x - t - ((k : ℂ) + 1) / 2) / (x - t + ((k : ℂ) + 1) / 2)) • LinearMap.id := by
  intro τ'
  obtain ⟨T, j, hdimT, hdimj, hT, _, hj, _, htransition⟩ :=
    real_plane_exchange_lowest_circle_signed ρ h τ hτ m k hk v P hlow
  refine ⟨T, hT, ?_⟩
  intro x t A hA hAT hden
  let s := (x - t - ((k : ℂ) + 1) / 2) / (x - t + ((k : ℂ) + 1) / 2)
  have hT' : IntertwiningMap.llcomp τ πₘ πₘ A T = (1 : ℂ) • T := by
    simpa only [one_smul, IntertwiningMap.comp_def] using hAT
  have hAT' : A.toLinearMap.comp T.toLinearMap = T.toLinearMap :=
    congrArg (fun f : τ.IntertwiningMap πₘ ↦ f.toLinearMap) hAT
  have hJ : A.toLinearMap.comp j.toLinearMap = s • j.toLinearMap :=
    htransition x t A.toLinearMap hA hAT' hden
  have hj' : IntertwiningMap.llcomp τ' πₘ πₘ A j = s • j :=
    (Representation.IntertwiningMap.toLinearMap_injective τ' πₘ) hJ
  exact ⟨by simpa only [one_smul] using
    planeMultiplicity_endomorphism_eq_smul hdimT _ T hT 1 hT',
    planeMultiplicity_endomorphism_eq_smul hdimj _ j hj s hj'⟩

end ClassicalFPP.SectionFour.RealPlane
