import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneOriginalCircleDifferential
import ClassicalFPP.SectionFourPlaneOriginalHarishChandra

/-! The actual source and inducing circle differentials in the two Cartan normalizations. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance sourceCartanReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance sourceCartanTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "O₂" => planeOriginalPlaneCompact
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

/-- The compact source Cartan is minus twice i times the actual circle differential. -/
theorem planeOriginalSource_cartan {U : Type*} [AddCommGroup U] [Module ℂ U]
    [Module.Finite ℂ U] (τ : Representation ℂ planeCompactGroup U)
    (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ) (u : U) :
    planeCompactDifferential τ hτ cartanH u = (-2 * Complex.I) •
      finiteRepresentationDifferential inferInstance (τ.comp planeOriginalPlaneCompactInclusion)
        (hτ.comp planeOriginalPlaneCompactInclusion planeOriginalPlaneCompactInclusion_smooth)
          planeOriginalCircleTangent u := by
  rw [finiteRepresentationDifferential_comp_hom Iₖ Iₒ inferInstance τ hτ
    planeOriginalPlaneCompactInclusion planeOriginalPlaneCompactInclusion_smooth,
    planeCompactDifferential_real, planeOriginalCircleTangent_compactLie]
  rw [cartanH, map_smul, LinearMap.smul_apply]

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  [LieRingModule planeLie D] [LieModule ℂ planeLie D]
  (ρ : Representation ℂ O₂ D)
  (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ) (O₂).subtype ρ
    ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))

/-- The inducing Cartan is minus i times the actual circle differential. -/
theorem planeOriginalInducing_cartan (d : D) :
    ⁅planeH, d⁆ = -Complex.I •
      smoothLocallyFiniteDifferential h.isSmoothLocallyFinite planeOriginalCircleTangent d := by
  let R : Matrix (Fin 2) (Fin 2) ℂ := realMatrixLieInclusion (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
  have hd : smoothLocallyFiniteDifferential h.isSmoothLocallyFinite planeOriginalCircleTangent d =
      planeUntwistedAction R d := by
    rw [h.smoothLocallyFiniteDifferential_eq]
    change planeUntwistedAction (generalLinearMatrixLieEquiv (1 ⊗ₜ[ℝ]
      LieGroups.homLieDifferential (I := Iₒ) (J := I₂) (O₂).subtype planeOriginalCircleTangent)) d = _
    rw [generalLinearMatrixLieEquiv_tmul, one_smul, planeOriginalCircleTangent_matrix]
  have hp : planeTracelessProjection (-Complex.I • R) = planeH := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [planeTracelessProjection, planeH, R, realMatrixLieInclusion_apply]
  calc
    ⁅planeH, d⁆ = planeUntwistedAction (-Complex.I • R) d := by
      change ⁅planeH, d⁆ = ⁅planeTracelessProjection (-Complex.I • R), d⁆
      rw [hp]
    _ = -Complex.I • planeUntwistedAction R d := by rw [map_smul, LinearMap.smul_apply]
    _ = _ := congrArg (fun z : D ↦ -Complex.I • z) hd.symm

include h in
/-- The original inducing reflection reverses the normalized inducing Cartan. -/
theorem planeOriginalInducing_reflection_cartan (d : D) :
    ρ planeOriginalPlaneReflection ⁅planeH, d⁆ =
      -⁅planeH, ρ planeOriginalPlaneReflection d⁆ := by
  rw [planeOriginalInducing_cartan ρ h, map_smul]
  have he := smoothLocallyFiniteDifferential_adjoint h.isSmoothLocallyFinite
    planeOriginalPlaneReflection planeOriginalCircleTangent d
  rw [planeOriginalPlaneReflection_adjoint, map_neg, LinearMap.neg_apply] at he
  rw [he, planeOriginalInducing_cartan ρ h, smul_neg]

end ClassicalFPP.SectionFour.RealPlane
