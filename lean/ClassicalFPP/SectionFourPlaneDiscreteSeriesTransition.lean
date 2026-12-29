import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneDiscreteSeriesJointSimplicity
import ClassicalFPP.SectionFourPlaneVkTransition

/-! The fixed plane transition for the constructed two-string representation. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance planeTransitionReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance planeTransitionTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

private def fixedVkTransitionOfInvariant
    {D : Type*} [AddCommGroup D] [Module ℂ D] [Nontrivial D]
    [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (h : SmoothCompactCompatibility
      (IG := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (IK := 𝓘(ℝ, planeOriginalPlaneCompactModel))
      planeOriginalPlaneCompact.subtype ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    (hirr : ∀ S : Submodule ℂ D,
      (∀ g v, v ∈ S → ρ g v ∈ S) →
      (∀ Z v, v ∈ S →
        ((planeUntwistedAction (D := D)).comp
          (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom) Z v ∈ S) →
      S = ⊥ ∨ S = ⊤)
    (m k : ℕ) (hk : 2 ≤ k)
    (hlow : HasLowestPlaneCircleWeight (D := D) k) :=
  let σ := (planeUntwistedAction (D := D)).comp
    (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom
  letI : IsSimpleModule (jointActionAlgebra ρ σ) D := by
    apply (isSimpleModule_jointActionModule_iff ρ σ).mpr
    intro S hK hLie
    apply hirr S
    · simpa only [algebraActionRepresentation_jointActionCompactHom] using hK
    · change ∀ Z v, v ∈ S → σ Z v ∈ S at hLie
      exact hLie
  real_plane_exchange_fixed_Vk_signed ρ h m k hk hlow

/-- The fixed-$V_k$ transition for the constructed two-string module. -/
theorem planeDiscrete_fixedVk_transition (m k : ℕ) (hk : 2 ≤ k) :
    letI : LieRingModule planeLie planeDiscreteCarrier :=
      LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    letI : LieModule ℂ planeLie planeDiscreteCarrier :=
      LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    let ρ := planeDiscreteCompactAction k (by omega : 0 < k)
    let h := planeDiscreteUntwistedCompactCompatibility k (by omega : 0 < k)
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
          (planeNormalizedMatrixAction ρₘ (planeUntwistedAction (D := planeDiscreteCarrier))
            (planeSignedFibre_compactCompatibility ρ
              (planeUntwistedAction (D := planeDiscreteCarrier)) m h) x t Y) =
          (planeOppositeNormalizedMatrixAction ρₘ
            (planeUntwistedAction (D := planeDiscreteCarrier))
            (planeSignedFibre_compactCompatibility ρ
              (planeUntwistedAction (D := planeDiscreteCarrier)) m h) x t Y).comp A) →
        A.comp T.toLinearMap = T.toLinearMap →
        x - t + ((k : ℂ) + 1) / 2 ≠ 0 →
        A.comp j.toLinearMap =
          ((x - t - ((k : ℂ) + 1) / 2) /
            (x - t + ((k : ℂ) + 1) / 2)) • j.toLinearMap := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  have hkpos : 0 < k := by omega
  have hirr : ∀ S : Submodule ℂ planeDiscreteCarrier,
      (∀ g v, v ∈ S → planeDiscreteCompactAction k hkpos g v ∈ S) →
      (∀ Z v, v ∈ S →
        ((planeUntwistedAction (D := planeDiscreteCarrier)).comp
          (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom) Z v ∈ S) →
      S = ⊥ ∨ S = ⊤ := by
    intro S hK hLie
    apply planeDiscrete_jointInvariant_submodule_eq_bot_or_top k hkpos S hK
    intro Z v hv
    rw [← planeDiscreteActualLieAction_eq_untwisted k]
    exact hLie Z v hv
  exact fixedVkTransitionOfInvariant
    (planeDiscreteCompactAction k hkpos)
    (planeDiscreteUntwistedCompactCompatibility k hkpos)
    hirr m k hk (planeDiscrete_hasLowestPlaneCircleWeight k)

end ClassicalFPP.SectionFour.RealPlane
