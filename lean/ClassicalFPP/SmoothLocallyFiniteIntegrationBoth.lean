import ClassicalFPP.SmoothLocallyFiniteIntegration

/-! Integration of an intertwining map between two smooth locally finite
representations of a connected Lie group. -/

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
  [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
  [AddCommGroup D] [Module ℂ D] [Module ℝ D] [IsScalarTower ℝ ℂ D]

/-- For a connected real Lie group, a linear map between smooth locally
finite representations intertwines the group actions if it intertwines
their differentials. -/
theorem isIntertwining_of_bothSmoothLocallyFiniteDifferentials
    (τ : Representation ℂ K U) (ρ : Representation ℂ K D)
    (hτ : IsSmoothLocallyFinite (I := 𝓘(ℝ, E)) τ)
    (hρ : IsSmoothLocallyFinite (I := 𝓘(ℝ, E)) ρ) (φ : U →ₗ[ℂ] D)
    (hφ : ∀ (Z : GroupLieAlgebra 𝓘(ℝ, E) K) (u : U),
      φ (smoothLocallyFiniteDifferential hτ Z u) =
        smoothLocallyFiniteDifferential hρ Z (φ u)) :
    ∀ g u, φ (τ g u) = ρ g (φ u) := by
  classical
  intro g u
  obtain ⟨S, hu, hS, hSm⟩ :=
    hτ.exists_finite_subrepresentation_containing_finset ({u} : Finset U)
  have huS : u ∈ S.toSubmodule := hu u (Finset.mem_singleton_self u)
  let φS : S.toSubmodule →ₗ[ℂ] D := φ.comp S.toSubmodule.subtype
  have hφS (Z : GroupLieAlgebra 𝓘(ℝ, E) K) (v : S.toSubmodule) :
      φS (finiteRepresentationDifferential hS S.toRepresentation hSm Z v) =
        smoothLocallyFiniteDifferential hρ Z (φS v) := by
    change φ ((finiteRepresentationDifferential hS S.toRepresentation hSm Z v : U)) =
      smoothLocallyFiniteDifferential hρ Z (φ (v : U))
    rw [← smoothLocallyFiniteDifferential_apply_of_mem hτ S hS hSm Z v]
    exact hφ Z (v : U)
  have hi := isIntertwining_of_smoothLocallyFiniteDifferential
    S.toRepresentation ρ hSm hρ φS hφS g ⟨u, huS⟩
  simpa [φS, Subrepresentation.toRepresentation] using hi

end ClassicalFPP
