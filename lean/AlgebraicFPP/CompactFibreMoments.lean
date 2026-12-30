import SharedGK.Modules.Basic
import AlgebraicFPP.CompactFibreApproximation
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace CompactQuotient

open MeasureTheory TopologicalSpace
open scoped Classical

variable {A K : Type} [CommRing A] [Algebra ℝ A] [TopologicalSpace K] [CompactSpace K]
  (p : K → A →ₐ[ℝ] ℝ) (hp : ∀ a, Continuous fun k ↦ p k a)
  (f : K → ℝ) (hf : Continuous f) (he : ∀ k l, p k = p l → f k = f l)

variable [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
  [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]

include hp hf he in
/-- Vanishing of all regular moments forces a continuous function of
the image point to vanish identically. -/
theorem zero_of_fibre_moments (hm : ∀ a, ∫ k, p k a * f k ∂μ = 0) (k : K) :
    f k = 0 := by
  by_contra hn
  have integ (g : K → ℝ) (h : Continuous g) : Integrable g μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw : 0 < ∫ t, f t * f t ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero (hf.mul hf) (integ _ (hf.mul hf))
      (fun t ↦ mul_self_nonneg _) (show f k * f k ≠ 0 from mul_ne_zero hn hn)
  let w := ∫ t, f t * f t ∂μ
  let v := ∫ t, |f t| ∂μ
  have hv : 0 ≤ v := integral_nonneg fun t ↦ abs_nonneg _
  let ε := w / (v+1)
  have hε : 0 < ε := div_pos hw (by linarith)
  obtain ⟨a,ha⟩ := uniform_fibre_approximation p hp f hf he ε hε
  have hle (t : K) : f t * f t - p t a * f t ≤ ε * |f t| := by
    rw [← sub_mul]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (ha t).le (abs_nonneg _)
  have hu := integral_mono (μ := μ) (integ _ ((hf.mul hf).sub ((hp a).mul hf)))
    (integ _ (continuous_const.mul hf.abs)) hle
  change (∫ t, f t * f t - p t a * f t ∂μ) ≤ ∫ t, ε * |f t| ∂μ at hu
  rw [integral_sub (integ (fun t ↦ f t * f t) (hf.mul hf))
    (integ (fun t ↦ p t a * f t) ((hp a).mul hf)), hm a,
    sub_zero,integral_const_mul] at hu
  have heq : ε * (v+1) = w := div_mul_cancel₀ w (by linarith)
  change w ≤ ε * v at hu
  linarith

end CompactQuotient
end ABPTV
end ClassicalFPP
