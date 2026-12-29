import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneOriginalSourceOccurrence
import ClassicalFPP.SectionFourPlaneNormalizedTransition

/-! Construction of both compact maps in the actual real-plane transition. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance constructedTransitionReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance constructedTransitionTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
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
  (τ : Representation ℂ planeCompactGroup U)
  (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
  [Representation.IsIrreducible τ]

local notation "π" => planeOriginalSpecialOrthogonalInduction ρ
local notation "W" => planeOriginalCompactInducedSpace ρ
local notation "ε" => planeOriginalCompactEvaluation ρ
local notation "Γ₊" => planeNormalizedMatrixAction ρ (planeUntwistedAction (D := D)) h
local notation "Γ₋" => planeOppositeNormalizedMatrixAction ρ (planeUntwistedAction (D := D)) h

/-- Both original compact intertwiners are constructed before the split
parameters. Every source-normalized intertwiner between the actual normalized
ambient actions has the real-plane transition scalar on the constructed target. -/
theorem real_plane_exchange_constructed_intertwiners :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    ∀ (k : ℕ) (hk : 2 ≤ k) (v : U)
      (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
      (vp vm : D)
      (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-(k : ℂ)))
      (Pm : plane_sl2.HasPrimitiveVectorWith vm (-(k : ℂ)))
      (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤),
    ∃ (T : τ.IntertwiningMap π)
      (j : (planeTargetRepresentation τ hτ (planeCompactDifferential_real τ hτ) k v).IntertwiningMap π),
      T ≠ 0 ∧ ε (T v) = vp ∧ j ≠ 0 ∧
      (∀ z, ε (j z) = detectionEvaluation ((ε).comp T.toLinearMap) z.val) ∧
      ∀ (x t : ℂ) (A : W →ₗ[ℂ] W),
        (∀ Y, A.comp (Γ₊ x t Y) = (Γ₋ x t Y).comp A) →
        A.comp T.toLinearMap = T.toLinearMap →
        x - t + ((k : ℂ) + 1) / 2 ≠ 0 →
        A.comp j.toLinearMap =
          ((x - t - ((k : ℂ) + 1) / 2) / (x - t + ((k : ℂ) + 1) / 2)) • j.toLinearMap := by
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
  intro k hk v P vp vm Pp Pm hgen
  obtain ⟨T, hTv⟩ := exists_planeOriginalSourceOccurrence ρ h τ hτ k (by omega) v P vp Pp
  have hv : ε (T v) ≠ 0 := hTv ▸ Pp.ne_zero
  have hT : T ≠ 0 := by
    intro he
    have hz := hTv
    rw [he] at hz
    exact Pp.ne_zero hz.symm
  obtain ⟨j, hj, hεj, hAj⟩ := real_plane_exchange_normalized_induction_uniform ρ h τ hτ
    T k hk v P hv vp vm Pp Pm hgen
  exact ⟨T, j, hT, hTv, hj, hεj, hAj⟩

end ClassicalFPP.SectionFour.RealPlane
