import ClassicalFPP.SectionFourPlaneOriginalCircle
import ClassicalFPP.SmoothLocallyFiniteIntegration

/-! A circle-and-reflection criterion for the original orthogonal plane intertwiners. -/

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

/-- The original special orthogonal plane inclusion. -/
def planeOriginalSpecialOrthogonalPlaneInclusion : SO₂ →* O₂ :=
  (H).subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := Fin 2))

theorem planeOriginalSpecialOrthogonalPlaneInclusion_smooth :
    ContMDiff Iₒ Iₒ ∞ planeOriginalSpecialOrthogonalPlaneInclusion :=
  contMDiff_typeASpecialOrthogonal_inclusion (0 : Fin 2)

variable {U D : Type*} [AddCommGroup U] [Module ℂ U] [Module ℝ U]
  [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
  [AddCommGroup D] [Module ℂ D] [Module ℝ D] [IsScalarTower ℝ ℂ D]

/-- A linear map between original orthogonal-plane representations is an
intertwiner if it commutes with the actual circle differential and the
original coordinate reflection. The target need only be smooth locally finite. -/
theorem planeOriginalCircleReflection_intertwines
    (τ : Representation ℂ O₂ U) (ρ : Representation ℂ O₂ D)
    (hτ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance τ)
    (hρ : IsSmoothLocallyFinite (I := Iₒ) ρ) (φ : U →ₗ[ℂ] D)
    (hZ : ∀ u, φ (finiteRepresentationDifferential inferInstance τ hτ
        planeOriginalCircleTangent u) =
      smoothLocallyFiniteDifferential hρ planeOriginalCircleTangent (φ u))
    (hR : ∀ u, φ (τ planeOriginalPlaneReflection u) =
      ρ planeOriginalPlaneReflection (φ u)) :
    ∀ g u, φ (τ g u) = ρ g (φ u) := by
  have hD (X : GroupLieAlgebra Iₒ O₂) (u : U) :
      φ (finiteRepresentationDifferential inferInstance τ hτ X u) =
        smoothLocallyFiniteDifferential hρ X (φ u) := by
    obtain ⟨a, rfl⟩ := planeOriginalCircleTangent_spans X
    rw [map_smul, LinearMap.smul_apply, LinearMap.map_smul_of_tower,
      hZ, map_smul, LinearMap.smul_apply]
  let i := planeOriginalSpecialOrthogonalPlaneInclusion
  let hi := planeOriginalSpecialOrthogonalPlaneInclusion_smooth
  have hSO : ∀ (g : SO₂) (u : U), φ (τ (i g) u) = ρ (i g) (φ u) := by
    apply isIntertwining_of_smoothLocallyFiniteDifferential (τ.comp i) (ρ.comp i)
      (hτ.comp i hi) (hρ.comp i hi) φ
    intro X u
    rw [finiteRepresentationDifferential_comp_hom Iₒ Iₒ inferInstance τ hτ i hi,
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
