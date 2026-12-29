import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

namespace ClassicalFPP

open Module

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- A nonzero map is nonzero on an eigenspace whenever the eigenspaces span. -/
theorem exists_eigenvector_not_killed (T : Module.End ℂ V) (φ : V →ₗ[ℂ] W)
    (hspan : (⨆ u : ℂ, T.eigenspace u) = ⊤) (hφ : φ ≠ 0) :
    ∃ (u : ℂ) (v : V), v ≠ 0 ∧ T v = u • v ∧ φ v ≠ 0 := by
  classical
  by_contra h
  have hs : (⨆ u : ℂ, T.eigenspace u) ≤ LinearMap.ker φ := by
    apply iSup_le
    intro u v hv
    rw [LinearMap.mem_ker]
    by_contra hn
    apply h
    refine ⟨u, v, ?_, Module.End.mem_eigenspace_iff.mp hv, hn⟩
    intro he
    rw [he, map_zero] at hn
    exact hn rfl
  have hk : LinearMap.ker φ = ⊤ := top_unique (by simpa only [hspan] using hs)
  exact hφ (LinearMap.ker_eq_top.mp hk)

/-- A detected circle weight is bounded by the scalar factor and the actual compact spectrum. -/
theorem circle_weight_inequality_of_intertwining
    (T : Module.End ℂ V) (D : Module.End ℂ W) (φ : V →ₗ[ℂ] W)
    (hspan : (⨆ u : ℂ, T.eigenspace u) = ⊤) (hφ : φ ≠ 0)
    (t k M : ℝ) (he : ∀ v, D (φ v) = φ (T v) + (t : ℂ) • φ v)
    (hupper : ∀ u, T.HasEigenvalue u → u.re ≤ M)
    (hlower : ∀ u, D.HasEigenvalue u → k ≤ u.re) :
    k ≤ |t| + M := by
  obtain ⟨u, v, hv, hTv, hφv⟩ := exists_eigenvector_not_killed T φ hspan hφ
  have hu : T.HasEigenvalue u :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hTv, hv⟩
  have hDv : D (φ v) = (u + (t : ℂ)) • φ v := by
    rw [he, hTv, map_smul, add_smul]
  have hm := hlower (u + t)
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hDv, hφv⟩)
  simp only [Complex.add_re, Complex.ofReal_re] at hm
  linarith [hupper u hu, le_abs_self t]

end ClassicalFPP
