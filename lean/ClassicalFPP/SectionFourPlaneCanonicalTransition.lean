import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneCanonicalCompactType
import ClassicalFPP.SectionFourPlaneSignedLowestTransition

/-! The real-plane transition with its compact type constructed in the
actual symmetric power of the defining special orthogonal representation. -/

noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance canonicalTransitionReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance canonicalTransitionTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  [LieRingModule planeLie D] [LieModule ℂ planeLie D]
  (ρ : Representation ℂ planeOriginalPlaneCompact D)
  (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
    planeOriginalPlaneCompact.subtype ρ
    ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
  [IsSimpleModule (jointActionAlgebra ρ ((planeUntwistedAction (D := D)).comp
    (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D]

variable (m : ℕ)

local notation "ρₘ" => planeSignedFibreRepresentation ρ m
local notation "hₘ" => planeSignedFibre_compactCompatibility ρ (planeUntwistedAction (D := D)) m h
local notation "πₘ" => planeOriginalSpecialOrthogonalInduction ρₘ
local notation "Wₘ" => planeOriginalCompactInducedSpace ρₘ
local notation "εₘ" => planeOriginalCompactEvaluation ρₘ
local notation "Γ₊ₘ" => planeNormalizedMatrixAction ρₘ (planeUntwistedAction (D := D)) hₘ
local notation "Γ₋ₘ" => planeOppositeNormalizedMatrixAction ρₘ (planeUntwistedAction (D := D)) hₘ

include m in
/-- For the compact type constructed inside the symmetric power, both
compact multiplicities are one and every normalized Lie intertwiner has
the real-plane transition coefficient. -/
theorem real_plane_exchange_constructed_compact_signed (k : ℕ) (hk : 2 ≤ k)
    (hlow : HasLowestPlaneCircleWeight (D := D) k) :
    ∃ (R : Representation ℂ planeCompactGroup (Sym[ℂ]^k (Fin 3 → ℂ)))
      (hS : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)))
      (hs : IsSmoothFiniteRepresentation (I := Iₖ) hS R)
      (Q : Subrepresentation R)
      (hQ : IsSimpleOrder (Subrepresentation Q.toRepresentation)),
        Module.finrank ℂ Q.toSubmodule = 2 * k + 1 ∧
        letI : AddCommGroup Q.toSubmodule :=
          { (Submodule.addCommGroup Q.toSubmodule) with
            toAddCommMonoid := Submodule.addCommMonoid Q.toSubmodule }
        letI : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)) := hS
        letI : Module.Finite ℂ Q.toSubmodule := inferInstance
        let τ := Q.toRepresentation
        let hτ := planeRestrictedSmooth k R hS hs Q
        letI : LieRingModule compactLie Q.toSubmodule :=
          LieRingModule.compLieHom Q.toSubmodule (planeCompactDifferential τ hτ)
        letI : LieModule ℂ compactLie Q.toSubmodule :=
          LieModule.compLieHom Q.toSubmodule (planeCompactDifferential τ hτ)
        ∃ v : Q.toSubmodule,
          (∀ t : ℝ, τ (planeCircleRotation t) v =
            (((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ k) • v) ∧
          ∃ (T : τ.IntertwiningMap πₘ)
            (j : (planeTargetRepresentation τ hτ
              (planeCompactDifferential_real τ hτ) k v).IntertwiningMap πₘ),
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
                ((x - t - ((k : ℂ) + 1) / 2) /
                  (x - t + ((k : ℂ) + 1) / 2)) • j.toLinearMap := by
  obtain ⟨R, hS, hs, Q, hQ, hdim, v, hv0, hc, hvH, hvE⟩ :=
    exists_planeCompactPrimitiveType k
  letI : AddCommGroup Q.toSubmodule :=
    { (Submodule.addCommGroup Q.toSubmodule) with
      toAddCommMonoid := Submodule.addCommMonoid Q.toSubmodule }
  letI : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)) := hS
  letI : Module.Finite ℂ Q.toSubmodule := inferInstance
  letI : IsSimpleOrder (Subrepresentation
    (Q.toRepresentation : Representation ℂ planeCompactGroup Q.toSubmodule)) := hQ
  let τ := Q.toRepresentation
  let hτ := planeRestrictedSmooth k R hS hs Q
  have P := planeCompactPrimitive_for_transition k R hS hs Q v hv0 hvH hvE
  have htrans := real_plane_exchange_lowest_circle_signed ρ h τ hτ m k hk v P hlow
  exact ⟨R, hS, hs, Q, hQ, hdim, v, hc, htrans⟩

end ClassicalFPP.SectionFour.RealPlane
