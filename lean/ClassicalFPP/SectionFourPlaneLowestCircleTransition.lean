import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneConstructedTransition
import ClassicalFPP.SectionFourPlaneOriginalTargetMultiplicity
import ClassicalFPP.SectionFourPlaneLowestCircle

/-! The real-plane transition from the intrinsic lowest-circle-weight hypotheses. -/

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

private local instance lowestTransitionReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance lowestTransitionTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

variable {U D : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]
  (ρ : Representation ℂ planeOriginalPlaneCompact D)
  (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ) planeOriginalPlaneCompact.subtype ρ
    ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
  [IsSimpleModule (jointActionAlgebra ρ ((planeUntwistedAction (D := D)).comp
    (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D]
  (τ : Representation ℂ planeCompactGroup U)
  (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
  [Representation.IsIrreducible τ]

local notation "π" => planeOriginalSpecialOrthogonalInduction ρ
local notation "W" => planeOriginalCompactInducedSpace ρ
local notation "ε" => planeOriginalCompactEvaluation ρ
local notation "Γ₊" => planeNormalizedMatrixAction ρ (planeUntwistedAction (D := D)) h
local notation "Γ₋" => planeOppositeNormalizedMatrixAction ρ (planeUntwistedAction (D := D)) h

/-- Both compact occurrences, both multiplicities, and the uniform transition
follow from irreducibility and the original lowest circle weight. No primitive
generators, source map, target map, or multiplicity assertion is assumed. -/
theorem real_plane_exchange_lowest_circle :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    ∀ (k : ℕ) (hk : 2 ≤ k) (v : U)
      (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
      (hlow : HasLowestPlaneCircleWeight (D := D) k),
    ∃ (T : τ.IntertwiningMap π)
      (j : (planeTargetRepresentation τ hτ (planeCompactDifferential_real τ hτ) k v).IntertwiningMap π),
      Module.finrank ℂ (τ.IntertwiningMap π) = 1 ∧
      Module.finrank ℂ ((planeTargetRepresentation τ hτ
        (planeCompactDifferential_real τ hτ) k v).IntertwiningMap π) = 1 ∧
      T ≠ 0 ∧ ε (T v) ≠ 0 ∧ j ≠ 0 ∧
      (∀ z, ε (j z) = detectionEvaluation ((ε).comp T.toLinearMap) z.val) ∧
      ∀ (x t : ℂ) (A : W →ₗ[ℂ] W),
        (∀ Y, A.comp (Γ₊ x t Y) = (Γ₋ x t Y).comp A) →
        A.comp T.toLinearMap = T.toLinearMap →
        x - t + ((k : ℂ) + 1) / 2 ≠ 0 →
        A.comp j.toLinearMap =
          ((x - t - ((k : ℂ) + 1) / 2) / (x - t + ((k : ℂ) + 1) / 2)) • j.toLinearMap := by
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
  intro k hk v P hlow
  obtain ⟨vp, vm, Pp, Pm, hgen⟩ := exists_planeOriginalPrimitiveGenerators ρ h k hk hlow
  obtain ⟨T, j, hT, hTv, hj, hεj, hAj⟩ :=
    real_plane_exchange_constructed_intertwiners ρ h τ hτ k hk v P vp vm Pp Pm hgen
  have hv : ε (T v) ≠ 0 := hTv ▸ Pp.ne_zero
  refine ⟨T, j, ?_, ?_, hT, hv, hj, hεj, hAj⟩
  · exact planeOriginalSourceMultiplicity_one ρ τ h hτ k (by omega) v P vp vm Pp Pm hgen
  · exact planeTargetRepresentation_multiplicity_one (U := U) ρ h τ hτ
      (planeCompactDifferential_real τ hτ) k (by omega) v P
      ((ε).comp T.toLinearMap) hv vp vm Pp Pm hgen j hj

end ClassicalFPP.SectionFour.RealPlane
