import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteDifferential

/-! Integration of an intertwining map into a smooth locally finite representation. -/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {E K U D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group K] [TopologicalSpace K] [T2Space K] [ConnectedSpace K]
  [ChartedSpace E K] [LieGroup 𝓘(ℝ, E) ∞ K]
  [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
  [AddCommGroup D] [Module ℂ D] [Module ℝ D] [IsScalarTower ℝ ℂ D]

/-- For a connected real Lie group, a linear map from a smooth finite
representation into a smooth locally finite representation intertwines the
group actions whenever it intertwines their actual differentials. -/
theorem isIntertwining_of_smoothLocallyFiniteDifferential
    (τ : Representation ℂ K U) (ρ : Representation ℂ K D)
    (hτ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E)) inferInstance τ)
    (hρ : IsSmoothLocallyFinite (I := 𝓘(ℝ, E)) ρ) (φ : U →ₗ[ℂ] D)
    (hφ : ∀ (Z : GroupLieAlgebra 𝓘(ℝ, E) K) (u : U),
      φ (finiteRepresentationDifferential inferInstance τ hτ Z u) =
        smoothLocallyFiniteDifferential hρ Z (φ u)) :
    ∀ g u, φ (τ g u) = ρ g (φ u) := by
  classical
  let b := Module.finBasis ℂ U
  let s : Finset D := Finset.univ.image (fun i ↦ φ (b i))
  obtain ⟨S, hs, hS, hSm⟩ := hρ.exists_finite_subrepresentation_containing_finset s
  let := hS
  have hmem (u : U) : φ u ∈ S.toSubmodule := by
    rw [← b.sum_repr u, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    exact S.toSubmodule.smul_mem _ (hs (φ (b i))
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  let φS : U →ₗ[ℂ] S.toSubmodule := φ.codRestrict S.toSubmodule hmem
  have hφS (Z : GroupLieAlgebra 𝓘(ℝ, E) K) (u : U) :
      φS (finiteRepresentationDifferential inferInstance τ hτ Z u) =
        finiteRepresentationDifferential hS S.toRepresentation hSm Z (φS u) := by
    apply Subtype.ext
    change φ (finiteRepresentationDifferential inferInstance τ hτ Z u) = _
    rw [hφ]
    exact smoothLocallyFiniteDifferential_apply_of_mem hρ S hS hSm Z (φS u)
  have hi := isIntertwining_of_finiteRepresentationDifferential
    inferInstance hS τ S.toRepresentation hτ hSm φS hφS
  intro g u
  exact congrArg Subtype.val (hi g u)

end ClassicalFPP
