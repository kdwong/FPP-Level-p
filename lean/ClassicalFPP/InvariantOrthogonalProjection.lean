import SharedGK.Modules.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Algebra.Lie.Submodule
import Mathlib.Algebra.Lie.OfAssociative

/-! Orthogonal projection onto an invariant subspace with invariant adjoints. -/

noncomputable section
open scoped InnerProductSpace
set_option autoImplicit false

namespace ClassicalFPP

attribute [local instance] LieRing.ofAssociativeRing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A subspace invariant under an operator and its adjoint has a commuting
orthogonal projection. -/
theorem invariant_submodule_starProjection_commutes
    (S : Submodule ℂ V) [S.HasOrthogonalProjection]
    (A B : Module.End ℂ V)
    (hadj : ∀ u v, ⟪A u, v⟫_ℂ = ⟪u, B v⟫_ℂ)
    (hA : ∀ u ∈ S, A u ∈ S) (hB : ∀ u ∈ S, B u ∈ S) (v : V) :
    S.starProjection (A v) = A (S.starProjection v) := by
  apply S.eq_starProjection_of_mem_of_inner_eq_zero (hA _ (S.starProjection_apply_mem v))
  intro w hw
  rw [← A.map_sub, hadj]
  exact S.starProjection_inner_eq_zero v (B w) (hB w hw)

/-- Orthogonal projection onto an actual Lie submodule intertwines the
original Lie action whenever the adjoints are again Lie operators. -/
theorem lieSubmodule_starProjection_lie
    {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [LieRingModule g V] [LieModule ℂ g V]
    (J : g → g) (hadj : ∀ X : g, ∀ u v : V, ⟪⁅X, u⁆, v⟫_ℂ = ⟪u, ⁅J X, v⁆⟫_ℂ)
    (S : LieSubmodule ℂ g V) [S.toSubmodule.HasOrthogonalProjection]
    (X : g) (v : V) :
    S.toSubmodule.starProjection ⁅X, v⁆ = ⁅X, S.toSubmodule.starProjection v⁆ := by
  exact invariant_submodule_starProjection_commutes S.toSubmodule
    (LieModule.toEnd ℂ g V X) (LieModule.toEnd ℂ g V (J X)) (hadj X)
    (fun u hu ↦ S.lie_mem hu) (fun u hu ↦ S.lie_mem hu) v

end ClassicalFPP
