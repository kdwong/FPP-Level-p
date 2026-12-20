import ClassicalFPP.SectionFourPlaneCircleIntegration
import ClassicalFPP.SmoothLocallyFiniteIntegrationBoth

/-! Circle-and-reflection integration for two locally finite orthogonal-plane
representations. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O₂" => planeOriginalPlaneCompact
local notation "SO₂" => ↥(Matrix.specialOrthogonalGroup (Fin 2) ℝ)
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "H" => (GeneralLinearGroup.det.comp (O₂).subtype).ker

variable {U D : Type*} [AddCommGroup U] [Module ℂ U] [Module ℝ U]
  [IsScalarTower ℝ ℂ U]
  [AddCommGroup D] [Module ℂ D] [Module ℝ D] [IsScalarTower ℝ ℂ D]

/-- An intertwiner of the circle differentials and the coordinate reflection
intertwines the full orthogonal-plane actions when both representations are
smooth and locally finite. -/
theorem planeOriginalCircleReflection_intertwines_bothLocallyFinite
    (τ : Representation ℂ O₂ U) (ρ : Representation ℂ O₂ D)
    (hτ : IsSmoothLocallyFinite (I := Iₒ) τ)
    (hρ : IsSmoothLocallyFinite (I := Iₒ) ρ) (φ : U →ₗ[ℂ] D)
    (hZ : ∀ u, φ (smoothLocallyFiniteDifferential hτ
        planeOriginalCircleTangent u) =
      smoothLocallyFiniteDifferential hρ planeOriginalCircleTangent (φ u))
    (hR : ∀ u, φ (τ planeOriginalPlaneReflection u) =
      ρ planeOriginalPlaneReflection (φ u)) :
    ∀ g u, φ (τ g u) = ρ g (φ u) := by
  have hD (X : GroupLieAlgebra Iₒ O₂) (u : U) :
      φ (smoothLocallyFiniteDifferential hτ X u) =
        smoothLocallyFiniteDifferential hρ X (φ u) := by
    obtain ⟨a, rfl⟩ := planeOriginalCircleTangent_spans X
    rw [map_smul, LinearMap.smul_apply, LinearMap.map_smul_of_tower,
      hZ, map_smul, LinearMap.smul_apply]
  let i := planeOriginalSpecialOrthogonalPlaneInclusion
  let hi := planeOriginalSpecialOrthogonalPlaneInclusion_smooth
  have hSO : ∀ (g : SO₂) (u : U), φ (τ (i g) u) = ρ (i g) (φ u) := by
    apply isIntertwining_of_bothSmoothLocallyFiniteDifferentials
      (τ.comp i) (ρ.comp i) (hτ.comp i hi) (hρ.comp i hi) φ
    intro X u
    rw [smoothLocallyFiniteDifferential_comp_hom hτ i hi,
      smoothLocallyFiniteDifferential_comp_hom hρ i hi]
    exact hD _ u
  have hH (g : O₂) (hg : g ∈ H) (u : U) : φ (τ g u) = ρ g (φ u) := by
    obtain ⟨s, hs⟩ := typeASpecialOrthogonalToDeterminantKernel_surjective
      (⟨g, hg⟩ : H)
    have he : i s = g := congrArg Subtype.val hs
    simpa only [he] using hSO s u
  intro g u
  rcases typeAOrthogonal_mem_kernel_or_translate (1 : Fin 2) g with hg | hg
  · exact hH g hg u
  · let r := planeOriginalPlaneReflection
    let c := r⁻¹ * g
    have hc : c ∈ H := hg
    have he : g = r * c := by simp [c]
    calc
      φ (τ g u) = φ (τ r (τ c u)) := by rw [he, map_mul, Module.End.mul_apply]
      _ = ρ r (φ (τ c u)) := hR (τ c u)
      _ = ρ r (ρ c (φ u)) := congrArg (ρ r) (hH c hc u)
      _ = ρ g (φ u) := by rw [← Module.End.mul_apply, ← map_mul, ← he]

end ClassicalFPP.SectionFour.RealPlane
