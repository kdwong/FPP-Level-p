import ClassicalFPP.CompactDualCompletion
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section

namespace ClassicalFPP.CompactHecke

variable {C ι V U : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (c : TauCeti.Comodule ℂ C V)

/-- One finite compact cut fixes the entire conjugate-linear image of a
finite-dimensional coefficient space, and every larger cut does the same. -/
theorem inverseCut_eventually_id_on_finiteType (f : U →ₗ⋆[ℂ] V) :
    ∃ s₀ : Finset ι, ∀ s, s₀ ⊆ s → ∀ u, inverseCut D hD c s (f u) = f u := by
  classical
  let b := Module.finBasis ℂ U
  choose t ht using fun i ↦ inverseCut_eventually_id D hD c (f (b i))
  refine ⟨Finset.univ.biUnion t, ?_⟩
  intro s hs
  have h : (inverseCut D hD c s).comp f = f := b.ext (fun i ↦ ht i s (by
    intro a ha
    exact hs (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩)))
  exact LinearMap.congr_fun h

end ClassicalFPP.CompactHecke
