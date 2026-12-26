import ClassicalFPP.InvariantOrthogonalProjection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-! The highest Hermitian coefficient descends through every detecting quotient. -/

noncomputable section
open scoped InnerProductSpace
set_option autoImplicit false

namespace ClassicalFPP

variable {I V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- If a quotient detects a one-dimensional highest-character space,
its highest Hermitian coefficient descends to the actual quotient. -/
theorem exists_functional_of_detected_highest_line
    (A : I → Module.End ℂ V) (χ : I → ℂ)
    (hA : ∀ i, ∀ u v : V, ⟪A i u, v⟫_ℂ = ⟪u, A i v⟫_ℂ)
    (v : V) (hline : (⨅ i, Module.End.eigenspace (A i) (χ i)) = ℂ ∙ v)
    (f : V →ₗ[ℂ] W) (hf : Function.Surjective f)
    (hker : ∀ i, ∀ u : V, f u = 0 → f (A i u) = 0) (hfv : f v ≠ 0) :
    ∃ l : W →ₗ[ℂ] ℂ, ∀ u : V, l (f u) = ⟪v, u⟫_ℂ := by
  let K := f.ker
  let P := K.starProjection
  have hstable (i : I) (u : V) (hu : u ∈ K) : A i u ∈ K := hker i u hu
  have hcomm (i : I) (u : V) : P (A i u) = A i (P u) :=
    invariant_submodule_starProjection_commutes K (A i) (A i) (hA i)
      (hstable i) (hstable i) u
  have hv : v ∈ ⨅ i, Module.End.eigenspace (A i) (χ i) := by
    rw [hline]
    exact Submodule.subset_span (Set.mem_singleton v)
  have hPv : P v ∈ ⨅ i, Module.End.eigenspace (A i) (χ i) := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    apply Module.End.mem_eigenspace_iff.mpr
    rw [← hcomm, Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv i), map_smul]
  rw [hline] at hPv
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hPv
  have hfc : c • f v = 0 := by
    rw [← map_smul, hc]
    exact K.starProjection_apply_mem v
  have hc0 : c = 0 := (smul_eq_zero.mp hfc).resolve_right hfv
  have hP0 : P v = 0 := hc.symm.trans (by rw [hc0, zero_smul])
  have hkl : K ≤ (innerₛₗ ℂ v).ker := by
    intro u hu
    change ⟪v, u⟫_ℂ = 0
    have h := K.starProjection_inner_eq_zero v u hu
    change ⟪v - P v, u⟫_ℂ = 0 at h
    simpa only [hP0, sub_zero] using h
  let e := f.quotKerEquivOfSurjective hf
  let l := (K.liftQ (innerₛₗ ℂ v) hkl).comp e.symm.toLinearMap
  refine ⟨l, fun u ↦ ?_⟩
  change (K.liftQ (innerₛₗ ℂ v) hkl) ((f.quotKerEquivOfSurjective hf).symm (f u)) = ⟪v, u⟫_ℂ
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

end ClassicalFPP
