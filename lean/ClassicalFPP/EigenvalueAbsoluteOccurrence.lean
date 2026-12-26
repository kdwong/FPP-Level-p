import ClassicalFPP.EigenvalueOccurrence
import Mathlib.Algebra.Order.Group.Abs

namespace ClassicalFPP

open Module

/-- Both orientations of an inducing circle spectrum give the same absolute weight inequality. -/
theorem circle_abs_weight_inequality_of_intertwining
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (T : Module.End ℂ V) (D : Module.End ℂ W) (φ : V →ₗ[ℂ] W)
    (hspan : (⨆ u : ℂ, T.eigenspace u) = ⊤) (hφ : φ ≠ 0)
    (t k M : ℝ) (he : ∀ v, D (φ v) = φ (T v) + (t : ℂ) • φ v)
    (hupper : ∀ u, T.HasEigenvalue u → |u.re| ≤ M)
    (hlower : ∀ u, D.HasEigenvalue u → k ≤ |u.re|) :
    k ≤ |t| + M := by
  obtain ⟨u, v, hv, hTv, hφv⟩ := exists_eigenvector_not_killed T φ hspan hφ
  have hu : T.HasEigenvalue u :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hTv, hv⟩
  have hDv : D (φ v) = (u + (t : ℂ)) • φ v := by
    rw [he, hTv, map_smul, add_smul]
  have hm := hlower (u + t)
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hDv, hφv⟩)
  simp only [Complex.add_re, Complex.ofReal_re] at hm
  linarith [hupper u hu, abs_add_le u.re t]

end ClassicalFPP
