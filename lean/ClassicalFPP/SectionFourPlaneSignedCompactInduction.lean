import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneSignedFibre
import ClassicalFPP.SectionFourPlaneSignedNormalization
import ClassicalFPP.SectionFourPlaneOriginalCompactInduction
import ClassicalFPP.SectionFourPlaneSignedHarishChandra

/-!
# Compact induction from the signed plane fibre

If the orthogonal-plane representation is a Harish-Chandra module for the
plane Lie action, its determinant twist is a Harish-Chandra module for the
same Lie action. Normalized induction supplies an ambient Lie action on
the compact induction of this twisted representation.
The parabolic evaluation is the signed normalized inducing action because
the sign character has zero Lie differential.
-/

noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Iₘ" => 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "Iₚ" => 𝓘(ℝ, planeRealParabolicAlgebra)
local notation "GL₃" => Matrix.GeneralLinearGroup (Fin 3) ℝ

variable {D : Type*} [AddCommGroup D] [Module ℂ D]

/-- Normalized induction from the signed compact fibre has the signed
parabolic evaluation, compact differential, and compact covariance. -/
theorem exists_planeSignedSpecialOrthogonalAction
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D)
    (m : ℕ)
    (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype ρ
      (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    (x t : ℂ) :
    let W := planeOriginalCompactInducedSpace (planeSignedFibreRepresentation ρ m)
    let π := planeOriginalSpecialOrthogonalInduction (planeSignedFibreRepresentation ρ m)
    ∃ Γ : (ℂ ⊗[ℝ] GroupLieAlgebra Iₘ GL₃) →ₗ⁅ℂ⁆ Module.End ℂ W,
      (∀ g X (f : W), π g (Γ X f) =
        Γ (complexifiedGroupAdjoint (I := Iₘ) planeCompactGeneralLinear g X) (π g f)) ∧
      (∀ Z : GroupLieAlgebra Iₖ planeCompactGroup,
        Γ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ)
          planeCompactGeneralLinear Z) =
          smoothLocallyFiniteDifferential
            (planeOriginalSpecialOrthogonalInduction_smooth
              (planeSignedFibreRepresentation ρ m)) Z) ∧
      (∀ Z : GroupLieAlgebra Iₚ planeRealParabolicGroup, ∀ f : W,
        planeOriginalCompactEvaluation (planeSignedFibreRepresentation ρ m)
          (Γ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ)
            planeRealParabolicGroup.subtype Z) f) =
          planeSignedOriginalInducingAction σ m x t (1 ⊗ₜ[ℝ] Z)
            (planeOriginalCompactEvaluation (planeSignedFibreRepresentation ρ m) f)) := by
  obtain ⟨Γ, hcov, hK, hP⟩ :=
    exists_planeOriginalSpecialOrthogonalAction
      (planeSignedFibreRepresentation ρ m) σ
      (planeSignedFibre_compactCompatibility ρ σ m h) x t
  refine ⟨Γ, hcov, hK, ?_⟩
  intro Z f
  rw [planeSignedOriginalInducingAction_eq]
  exact hP Z f

end ClassicalFPP.SectionFour.RealPlane
