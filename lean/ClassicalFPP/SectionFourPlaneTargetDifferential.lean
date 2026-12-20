import ClassicalFPP.SectionFourPlaneOriginalSourceCartan

/-! Smoothness and the actual differentiated action of the constructed target representation. -/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

private local instance targetDifferentialReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance targetDifferentialTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  [LieRingModule compactLie U] [LieModule ℂ compactLie U]
  (τ : Representation ℂ planeCompactGroup U)
  (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
  (hτd : ∀ (X : GroupLieAlgebra Iₖ planeCompactGroup) (u : U),
    finiteRepresentationDifferential inferInstance τ hτ X u =
      ⁅planeCompactLieEquiv (1 ⊗ₜ[ℝ] X), u⁆)
  (k : ℕ) (v : U)

local notation "η" => planeTargetRepresentation τ hτ hτd k v
local notation "N" => targetSubmodule (k : ℂ) v

include τ hτ in
theorem planeTargetSubmodule_finite : Module.Finite ℂ N := by
  obtain ⟨hT, _⟩ := isSmoothFiniteRepresentation_tprod planeSourceRepresentation τ
    inferInstance inferInstance planeSourceRepresentation_smooth hτ
  letI := hT
  exact FiniteDimensional.of_injective (K := ℂ) (V := N)
    (V₂ := symmetricTracefree ⊗[ℂ] U)
    ((N).incl.toLinearMap : N →ₗ[ℂ] symmetricTracefree ⊗[ℂ] U)
    (show Function.Injective ((N).incl.toLinearMap : N →ₗ[ℂ] symmetricTracefree ⊗[ℂ] U)
      from fun x y hxy ↦ Subtype.ext hxy)

theorem planeTargetRepresentation_smooth :
    IsSmoothFiniteRepresentation (W := N) (I := Iₖ)
      (planeTargetSubmodule_finite τ hτ k v) η := by
  obtain ⟨hT, hστ⟩ := isSmoothFiniteRepresentation_tprod planeSourceRepresentation τ
    inferInstance inferInstance planeSourceRepresentation_smooth hτ
  exact isSmoothFiniteRepresentation_of_injective_intertwining
    (V := symmetricTracefree ⊗[ℂ] U) (W := N) hT (planeTargetSubmodule_finite τ hτ k v)
    (planeSourceRepresentation.tprod τ) η hστ (N).incl.toLinearMap Subtype.val_injective
    (planeTargetRepresentation_val τ hτ hτd k v)

theorem planeTargetRepresentation_differential (X : GroupLieAlgebra Iₖ planeCompactGroup) (z : N) :
    finiteRepresentationDifferential (V := N) (planeTargetSubmodule_finite τ hτ k v) η
      (planeTargetRepresentation_smooth τ hτ hτd k v) X z =
        ⁅planeCompactLieEquiv (1 ⊗ₜ[ℝ] X), z⁆ := by
  obtain ⟨hT, hστ⟩ := isSmoothFiniteRepresentation_tprod planeSourceRepresentation τ
    inferInstance inferInstance planeSourceRepresentation_smooth hτ
  apply Subtype.ext
  have hn := finiteRepresentationDifferential_natural_of_intertwining
    (V := symmetricTracefree ⊗[ℂ] U) (W := N) hT (planeTargetSubmodule_finite τ hτ k v)
    (planeSourceRepresentation.tprod τ) η hστ (planeTargetRepresentation_smooth τ hτ hτd k v)
    (N).incl.toLinearMap (planeTargetRepresentation_val τ hτ hτd k v) X z
  exact hn.trans (planeTensorRepresentation_real_differential τ hτ hτd hστ X z.val)

theorem planeTargetRepresentation_circle_cartan (z : N) :
    ⁅cartanH, z⁆ = (-2 * Complex.I) •
      finiteRepresentationDifferential (V := N) (planeTargetSubmodule_finite τ hτ k v)
        ((η).comp planeOriginalPlaneCompactInclusion)
        ((planeTargetRepresentation_smooth τ hτ hτd k v).comp
          planeOriginalPlaneCompactInclusion planeOriginalPlaneCompactInclusion_smooth)
        planeOriginalCircleTangent z := by
  have hc := finiteRepresentationDifferential_comp_hom (V := N) Iₖ Iₒ
    (planeTargetSubmodule_finite τ hτ k v) η
    (planeTargetRepresentation_smooth τ hτ hτd k v)
    planeOriginalPlaneCompactInclusion planeOriginalPlaneCompactInclusion_smooth
    planeOriginalCircleTangent
  have hz := congrArg (fun F : N →ₗ[ℂ] N ↦ F z) hc
  rw [hz, planeTargetRepresentation_differential, planeOriginalCircleTangent_compactLie]
  rw [cartanH, smul_lie]

end ClassicalFPP.SectionFour.RealPlane
