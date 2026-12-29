import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneOriginalHarishChandra

/-! The two normalized ambient actions on the same original compact representation. -/

noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance originalActionsReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance originalActionsTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Iₘ" => 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "𝔤" => GroupLieAlgebra Iₘ (Matrix.GeneralLinearGroup (Fin 3) ℝ)

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  (ρ : Representation ℂ planeOriginalPlaneCompact D)
  (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D)
  (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
    planeOriginalPlaneCompact.subtype ρ
    (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))

local notation "W" => planeOriginalCompactInducedSpace ρ
local notation "π" => planeOriginalSpecialOrthogonalInduction ρ
local notation "ε" => planeOriginalCompactEvaluation ρ

/-- Normalized parabolic induction acting on the fixed original compact space. -/
def planeNormalizedOriginalAction (x t : ℂ) :
    (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ W :=
  (exists_planeOriginalSpecialOrthogonalAction ρ σ h x t).choose

theorem planeNormalizedOriginalAction_covariant (x t : ℂ)
    (g : planeCompactGroup) (Z : ℂ ⊗[ℝ] 𝔤) (f : W) :
    π g (planeNormalizedOriginalAction ρ σ h x t Z f) =
      planeNormalizedOriginalAction ρ σ h x t
        (complexifiedGroupAdjoint (I := Iₘ) planeCompactGeneralLinear g Z) (π g f) :=
  (exists_planeOriginalSpecialOrthogonalAction ρ σ h x t).choose_spec.1 g Z f

theorem planeNormalizedOriginalAction_compact (x t : ℂ)
    (Z : GroupLieAlgebra Iₖ planeCompactGroup) :
    planeNormalizedOriginalAction ρ σ h x t
      (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) planeCompactGeneralLinear Z) =
        smoothLocallyFiniteDifferential (planeOriginalSpecialOrthogonalInduction_smooth ρ) Z :=
  (exists_planeOriginalSpecialOrthogonalAction ρ σ h x t).choose_spec.2.1 Z

theorem planeNormalizedOriginalAction_evaluation (x t : ℂ)
    (Z : GroupLieAlgebra 𝓘(ℝ, planeRealParabolicAlgebra) planeRealParabolicGroup) (f : W) :
    ε (planeNormalizedOriginalAction ρ σ h x t
      (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := 𝓘(ℝ, planeRealParabolicAlgebra)) (J := Iₘ)
        planeRealParabolicGroup.subtype Z) f) =
      planeOriginalInducingAction σ x t (1 ⊗ₜ[ℝ] Z) (ε f) :=
  (exists_planeOriginalSpecialOrthogonalAction ρ σ h x t).choose_spec.2.2 Z f

/-- The opposite normalized action uses the inverse-transpose twist of
the same inducing module and retains the same compact representation. -/
def planeOppositeNormalizedOriginalAction (x t : ℂ) :
    (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ W :=
  planeContragredientAction (planeNormalizedOriginalAction ρ
    (σ.comp (negativeTransposeLieEquiv 2).toLieHom)
    (planeOriginalCompactCompatibility_contragredient ρ σ h) (-x) (-t))

def planeNormalizedMatrixAction (x t : ℂ) : Mat →ₗ⁅ℂ⁆ Module.End ℂ W :=
  planeOriginalMatrixAction (planeNormalizedOriginalAction ρ σ h x t)

def planeOppositeNormalizedMatrixAction (x t : ℂ) : Mat →ₗ⁅ℂ⁆ Module.End ℂ W :=
  planeOriginalMatrixAction (planeOppositeNormalizedOriginalAction ρ σ h x t)

/-- The original normalized action has the required parabolic evaluation;
the formula is a consequence of actual induction. -/
theorem planeNormalizedMatrixAction_evaluation (x t : ℂ) (Y : planeParabolic) (f : W) :
    ε (planeNormalizedMatrixAction ρ σ h x t Y.val f) =
      normalizedPlaneInducingAction σ x t Y (ε f) :=
  planeOriginalMatrixAction_evaluation _ ε σ x t
    (planeNormalizedOriginalAction_evaluation ρ σ h x t) Y f

/-- The opposite parabolic formula follows from the actual group involution. -/
theorem planeOppositeNormalizedMatrixAction_evaluation (x t : ℂ)
    (Y : oppositePlaneParabolic) (f : W) :
    ε (planeOppositeNormalizedMatrixAction ρ σ h x t Y.val f) =
      normalizedOppositePlaneInducingAction σ x t Y (ε f) :=
  planeOriginalMatrixAction_opposite_evaluation _ ε σ x t
    (planeNormalizedOriginalAction_evaluation ρ
      (σ.comp (negativeTransposeLieEquiv 2).toLieHom)
      (planeOriginalCompactCompatibility_contragredient ρ σ h) (-x) (-t)) Y f

theorem planeNormalizedMatrixAction_covariant (x t : ℂ)
    (g : planeCompactGroup) (Y : symmetricTracefree) (f : W) :
    π g (planeNormalizedMatrixAction ρ σ h x t Y.val f) =
      planeNormalizedMatrixAction ρ σ h x t (planeSourceRepresentation g Y).val (π g f) :=
  planeOriginalMatrixAction_covariant _ π
    (planeNormalizedOriginalAction_covariant ρ σ h x t) g Y f

theorem planeOppositeNormalizedMatrixAction_covariant (x t : ℂ)
    (g : planeCompactGroup) (Y : symmetricTracefree) (f : W) :
    π g (planeOppositeNormalizedMatrixAction ρ σ h x t Y.val f) =
      planeOppositeNormalizedMatrixAction ρ σ h x t
        (planeSourceRepresentation g Y).val (π g f) :=
  planeOriginalMatrixAction_covariant _ π
    (planeContragredientAction_covariant _ π
      (planeNormalizedOriginalAction_covariant ρ
        (σ.comp (negativeTransposeLieEquiv 2).toLieHom)
        (planeOriginalCompactCompatibility_contragredient ρ σ h) (-x) (-t))) g Y f

theorem planeNormalizedMatrixAction_source
    {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (τ : Representation ℂ planeCompactGroup U)
    (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
    (T : τ.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ))
    (x t : ℂ) (X : compactLie) (u : U) :
    planeNormalizedMatrixAction ρ σ h x t X.val (T u) =
      T (planeCompactDifferential τ hτ X u) :=
  planeOriginalMatrixAction_source _ π (planeOriginalSpecialOrthogonalInduction_smooth ρ)
    τ hτ T (planeNormalizedOriginalAction_compact ρ σ h x t) X u

theorem planeOppositeNormalizedMatrixAction_source
    {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (τ : Representation ℂ planeCompactGroup U)
    (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
    (T : τ.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ))
    (x t : ℂ) (X : compactLie) (u : U) :
    planeOppositeNormalizedMatrixAction ρ σ h x t X.val (T u) =
      T (planeCompactDifferential τ hτ X u) := by
  change planeOriginalMatrixAction (planeContragredientAction _) X.val (T u) = _
  rw [planeContragredientAction_compact]
  exact planeNormalizedMatrixAction_source ρ
    (σ.comp (negativeTransposeLieEquiv 2).toLieHom)
    (planeOriginalCompactCompatibility_contragredient ρ σ h) τ hτ T (-x) (-t) X u

end ClassicalFPP.SectionFour.RealPlane
