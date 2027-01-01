import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagPlaneDegree
import ClassicalFPP.SectionFourPlaneTargetDifferential
import ClassicalFPP.SectionFourPlaneVkTransition

/-! A compact constituent of the normalized plane induction has degree at least the discrete degree. -/
noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1280000
set_option maxRecDepth 3000
set_option Elab.async false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance degreeReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance degreeTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  (τ : Representation ℂ planeCompactGroup U)
  (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
  [Representation.IsIrreducible τ]

include hτ in
theorem evaluated_degree (k : ℕ) (μ : Representation ℂ planeOriginalPlaneCompact planeDiscreteCarrier)
    (hμ : IsSmoothLocallyFinite (I := Iₒ) μ)
    (hd : ∀ d, planeDiscreteH k d = -Complex.I •
      smoothLocallyFiniteDifferential
        hμ planeOriginalCircleTangent d)
    (T : τ.IntertwiningMap (planeOriginalSpecialOrthogonalInduction μ)) (hT : T ≠ 0) :
    ∃ l : ℕ, k ≤ l ∧ Module.finrank ℂ U = 2*l + 1 := by
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule.IsIrreducible ℂ compactLie U := planeCompactDifferential_irreducible τ hτ
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  let θ := τ.comp planeOriginalPlaneCompactInclusion
  let hθ := hτ.comp planeOriginalPlaneCompactInclusion planeOriginalPlaneCompactInclusion_smooth
  have hH (u : U) : ⁅cartanH, u⁆ = (-2 * Complex.I) •
      finiteRepresentationDifferential inferInstance θ hθ planeOriginalCircleTangent u :=
    planeOriginalSource_cartan τ hτ u
  have hh (d : planeDiscreteCarrier) : ⁅planeH, d⁆ = -Complex.I •
      smoothLocallyFiniteDifferential hμ planeOriginalCircleTangent d := by
    change planeDiscreteLieAction k planeH d = _
    rw [planeDiscreteLieAction_H,hd]
  let S := planeOriginalFibreRestriction μ τ
  have h := plane_compactIntertwiner_cartan θ μ hθ hμ planeOriginalCircleTangent hH hh (S T)
  apply discrete_degree k (S T).toLinearMap
  · exact fun he ↦ hT (planeOriginalFibreRestriction_injective μ τ
      ((IntertwiningMap.ext he).trans (map_zero S).symm))
  intro w
  have e := h w
  change _ = (2 : ℂ) • planeDiscreteLieAction k planeH ((S T).toLinearMap w) at e
  rwa [planeDiscreteLieAction_H] at e

#print axioms evaluated_degree
end ClassicalFPP.SectionFour.RealPlane
