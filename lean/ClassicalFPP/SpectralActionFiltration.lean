import SharedGK.Modules.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section

namespace ClassicalFPP

/-- Suppose the commutator of the grading endomorphism with an action
is the action of the grading endomorphism on its argument. Acting by a
sum of eigenspaces sends a sum of eigenspaces into the sum indexed by
the pairwise sums of the allowed eigenvalues. -/
theorem action_maps_eigenspaceSums
    {N V : Type*} [AddCommGroup N] [Module ℂ N] [AddCommGroup V] [Module ℂ V]
    (H : Module.End ℂ N) (D : Module.End ℂ V) (ρ : N →ₗ[ℂ] Module.End ℂ V)
    (hρ : ∀ x v, D (ρ x v) = ρ (H x) v + ρ x (D v))
    (S T U : Set ℂ) (hadd : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U)
    (x : N) (hx : x ∈ ⨆ s ∈ S, H.eigenspace s) :
    (⨆ t ∈ T, D.eigenspace t).map (ρ x) ≤ ⨆ u ∈ U, D.eigenspace u := by
  let W := ⨆ u ∈ U, D.eigenspace u
  apply Submodule.map_le_iff_le_comap.mpr
  refine iSup₂_le fun t ht v hv ↦ ?_
  change ρ x v ∈ W
  let F : N →ₗ[ℂ] V := ρ.flip v
  have he : (⨆ s ∈ S, H.eigenspace s) ≤ W.comap F := by
    refine iSup₂_le fun s hs y hy ↦ ?_
    change ρ y v ∈ W
    apply (le_iSup_of_le (s + t) (le_iSup_of_le (hadd s hs t ht) le_rfl) :
      D.eigenspace (s + t) ≤ W)
    apply Module.End.mem_eigenspace_iff.mpr
    rw [hρ, Module.End.mem_eigenspace_iff.mp hy, Module.End.mem_eigenspace_iff.mp hv,
      map_smul, LinearMap.smul_apply, map_smul, add_smul]
  exact he hx

end ClassicalFPP
