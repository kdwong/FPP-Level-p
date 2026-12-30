import ClassicalFPP.SmoothLocallyFiniteIntegration

/-! Invariance under the actual differential of a smooth locally finite representation. -/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {E K D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group K] [TopologicalSpace K] [T2Space K] [ConnectedSpace K]
  [ChartedSpace E K] [LieGroup 𝓘(ℝ, E) ∞ K]
  [AddCommGroup D] [Module ℂ D] [Module ℝ D] [IsScalarTower ℝ ℂ D]

/-- A complex subspace of a smooth locally finite representation of a connected
real Lie group is invariant if it is stable under the actual orbit differential. -/
theorem submodule_invariant_of_smoothLocallyFiniteDifferential
    (ρ : Representation ℂ K D) (hρ : IsSmoothLocallyFinite (I := 𝓘(ℝ, E)) ρ)
    (N : Submodule ℂ D)
    (hN : ∀ (X : GroupLieAlgebra 𝓘(ℝ, E) K) (d : D), d ∈ N →
      smoothLocallyFiniteDifferential hρ X d ∈ N) :
    ∀ (g : K) (d : D), d ∈ N → ρ g d ∈ N := by
  intro g d hd
  obtain ⟨S, hdS, hS, hs₀⟩ := hρ d
  have hs : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E)) hS S.toRepresentation :=
    smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs₀
  let T := N.comap S.toSubmodule.subtype
  have hT (X : GroupLieAlgebra 𝓘(ℝ, E) K) (z : S.toSubmodule) (hz : z ∈ T) :
      finiteRepresentationDifferential hS S.toRepresentation hs X z ∈ T := by
    change (finiteRepresentationDifferential hS S.toRepresentation hs X z : D) ∈ N
    rw [← smoothLocallyFiniteDifferential_apply_of_mem hρ S hS hs X z]
    exact hN X z.val hz
  exact submodule_invariant_of_finiteRepresentationDifferential hS S.toRepresentation hs
    T hT g ⟨d, hdS⟩ hd

end ClassicalFPP
