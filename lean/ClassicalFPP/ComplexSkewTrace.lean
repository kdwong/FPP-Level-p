import ClassicalFPP.AdjointTrace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! Vanishing of the trace of a skew endomorphism over the complex numbers. -/

noncomputable section

namespace ClassicalFPP

/-- A skew endomorphism for a nondegenerate complex bilinear form has zero trace. -/
theorem complex_trace_eq_zero_of_bilinForm_skew
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : LinearMap.BilinForm ℂ V) (hB : B.Nondegenerate)
    (A : Module.End ℂ V) (hA : ∀ x y, B (A x) y = -B x (A y)) :
    LinearMap.trace ℂ V A = 0 := by
  let d := B.toDual hB
  have hc : d.conj A = -(Module.Dual.transpose (R := ℂ) A) := by
    ext f y
    change B (A (d.symm f)) y = -(f (A y))
    rw [hA, LinearMap.BilinForm.apply_toDual_symm_apply]
  have ht := LinearMap.trace_conj' A d
  rw [hc, map_neg (LinearMap.trace ℂ (Module.Dual ℂ V)),
    LinearMap.trace_transpose'] at ht
  have h2 : (2 : ℂ) * LinearMap.trace ℂ V A = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp ht.symm
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end ClassicalFPP
