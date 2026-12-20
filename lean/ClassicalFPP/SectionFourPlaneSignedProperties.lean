import ClassicalFPP.SectionFourPlaneSignedCircle
import ClassicalFPP.SectionFourPlaneSignedSmooth
import ClassicalFPP.SectionFourPlaneSignedAdmissibility

/-!
# Smoothness and finite multiplicities for the signed plane fibre

The determinant-sign character is smooth and self-inverse. Therefore its
integral powers preserve both smooth local finiteness and admissibility
of an orthogonal-plane representation.
-/

noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O₂" => planeOriginalPlaneCompact
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)

private local instance signedPropertiesReal (D : Type*) [AddCommGroup D] [Module ℂ D] :
    Module ℝ D := Module.restrictScalars ℝ ℂ D

private local instance signedPropertiesTower (D : Type*) [AddCommGroup D] [Module ℂ D] :
    IsScalarTower ℝ ℂ D := IsScalarTower.restrictScalars ℝ ℂ D

variable {D : Type*} [AddCommGroup D] [Module ℂ D]

/-- The determinant twist preserves smooth local finiteness. -/
theorem planeSignedFibre_smoothLocallyFinite
    (ρ : Representation ℂ O₂ D) (m : ℕ)
    (hρ : IsSmoothLocallyFinite (I := Iₒ) ρ) :
    IsSmoothLocallyFinite (I := Iₒ) (planeSignedFibreRepresentation ρ m) := by
  exact isSmoothLocallyFinite_scalarCharacterTwist
    (planePlaneDetSign ^ m) (planePlaneDetSign_pow_smooth_value m) ρ hρ

/-- The determinant twist preserves finite compact multiplicities. -/
theorem planeSignedFibre_admissible
    (ρ : Representation ℂ O₂ D) (m : ℕ)
    (hρ : IsAdmissible (I := Iₒ) ρ) :
    IsAdmissible (I := Iₒ) (planeSignedFibreRepresentation ρ m) := by
  have hχinv : ContMDiff Iₒ 𝓘(ℝ, ℂ) ∞
      (fun g : O₂ => ((((planePlaneDetSign ^ m)⁻¹) g : ℂˣ) : ℂ)) := by
    rw [planePlaneDetSign_pow_inv]
    exact planePlaneDetSign_pow_smooth_value m
  exact isAdmissible_scalarCharacterTwist (planePlaneDetSign ^ m) hχinv ρ hρ

end ClassicalFPP.SectionFour.RealPlane
