import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneVk
import ClassicalFPP.SectionFourPlaneSignedLowestTransition

/-! The real-plane transition for the fixed compact representation `V_k`. -/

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

private local instance fixedVkReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance fixedVkTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  [LieRingModule planeLie D] [LieModule ℂ planeLie D]
  (ρ : Representation ℂ planeOriginalPlaneCompact D)
  (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
    planeOriginalPlaneCompact.subtype ρ
    ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
  [IsSimpleModule (jointActionAlgebra ρ ((planeUntwistedAction (D := D)).comp
    (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D]

/-- For the fixed `V_k` of dimension `2k+1`, both compact multiplicities
are one, and every source-normalized intertwiner has the real-plane
transition coefficient. -/
theorem real_plane_exchange_fixed_Vk_signed (m k : ℕ) (hk : 2 ≤ k)
    (hlow : HasLowestPlaneCircleWeight (D := D) k) :
    let W := planeVkWitness k
    letI : AddCommGroup W.constituent.toSubmodule :=
      { (Submodule.addCommGroup W.constituent.toSubmodule) with
        toAddCommMonoid := Submodule.addCommMonoid W.constituent.toSubmodule }
    letI : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)) := W.finite
    letI : Module.Finite ℂ W.constituent.toSubmodule := inferInstance
    let τ := planeVk k
    let hτ := planeRestrictedSmooth k W.ambient W.finite W.smooth W.constituent
    letI : LieRingModule compactLie W.constituent.toSubmodule :=
      LieRingModule.compLieHom W.constituent.toSubmodule (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie W.constituent.toSubmodule :=
      LieModule.compLieHom W.constituent.toSubmodule (planeCompactDifferential τ hτ)
    let ρₘ := planeSignedFibreRepresentation ρ m
    let πₘ := planeOriginalSpecialOrthogonalInduction ρₘ
    let εₘ := planeOriginalCompactEvaluation ρₘ
    ∃ (T : τ.IntertwiningMap πₘ)
      (j : (planeTargetRepresentation τ hτ
        (planeCompactDifferential_real τ hτ) k W.highest).IntertwiningMap πₘ),
      Module.finrank ℂ (τ.IntertwiningMap πₘ) = 1 ∧
      Module.finrank ℂ ((planeTargetRepresentation τ hτ
        (planeCompactDifferential_real τ hτ) k W.highest).IntertwiningMap πₘ) = 1 ∧
      T ≠ 0 ∧ εₘ (T W.highest) ≠ 0 ∧ j ≠ 0 ∧
      (∀ z, εₘ (j z) = detectionEvaluation ((εₘ).comp T.toLinearMap) z.val) ∧
      ∀ (x t : ℂ) (A : planeOriginalCompactInducedSpace ρₘ →ₗ[ℂ]
          planeOriginalCompactInducedSpace ρₘ),
        (∀ Y, A.comp
          (planeNormalizedMatrixAction ρₘ (planeUntwistedAction (D := D))
            (planeSignedFibre_compactCompatibility ρ (planeUntwistedAction (D := D)) m h)
            x t Y) =
          (planeOppositeNormalizedMatrixAction ρₘ (planeUntwistedAction (D := D))
            (planeSignedFibre_compactCompatibility ρ (planeUntwistedAction (D := D)) m h)
            x t Y).comp A) →
        A.comp T.toLinearMap = T.toLinearMap →
        x - t + ((k : ℂ) + 1) / 2 ≠ 0 →
        A.comp j.toLinearMap =
          ((x - t - ((k : ℂ) + 1) / 2) /
            (x - t + ((k : ℂ) + 1) / 2)) • j.toLinearMap := by
  let W := planeVkWitness k
  letI : AddCommGroup W.constituent.toSubmodule :=
    { (Submodule.addCommGroup W.constituent.toSubmodule) with
      toAddCommMonoid := Submodule.addCommMonoid W.constituent.toSubmodule }
  letI : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)) := W.finite
  letI : Module.Finite ℂ W.constituent.toSubmodule := inferInstance
  letI : IsSimpleOrder (Subrepresentation
      (W.constituent.toRepresentation :
        Representation ℂ planeCompactGroup W.constituent.toSubmodule)) := W.irreducible
  let τ := W.constituent.toRepresentation
  let hτ := planeRestrictedSmooth k W.ambient W.finite W.smooth W.constituent
  have P := planeCompactPrimitive_for_transition k W.ambient W.finite
    W.smooth W.constituent W.highest W.highest_ne_zero W.cartan W.raising
  exact real_plane_exchange_lowest_circle_signed ρ h τ hτ m k hk W.highest P hlow

end ClassicalFPP.SectionFour.RealPlane
