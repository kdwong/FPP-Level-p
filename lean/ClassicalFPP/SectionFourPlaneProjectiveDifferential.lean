import ClassicalFPP.SectionFourPlaneProjectiveAnalytic
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Scalar differentiation of the projective-line coordinate along
real curves of plane matrices. -/

noncomputable section

open scoped ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

/-- The real derivative of the squared projective coordinate of a
nonzero plane vector along a curve. -/
theorem hasDerivAt_planeProjectiveRatio {a : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (ha : HasDerivAt a v t) (h0 : a t ≠ 0) :
    HasDerivAt (fun s ↦ a s / conj (a s))
      (v * (conj (a t))⁻¹ - a t * (((conj (a t)) ^ 2)⁻¹ * conj v)) t := by
  have hc : HasDerivAt (fun s ↦ conj (a s)) (conj v) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ha
  have hi0 : conj (a t) ≠ 0 := (map_ne_zero Complex.conjAe).2 h0
  have hi : HasDerivAt (fun s ↦ (conj (a s))⁻¹)
      (conj v * -((conj (a t)) ^ 2)⁻¹) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
        ((hasFDerivAt_inv hi0).restrictScalars ℝ).comp_hasDerivAt t hc
  have hcoef :
      v * (conj (a t))⁻¹ + a t * (conj v * -((conj (a t)) ^ 2)⁻¹) =
        v * (conj (a t))⁻¹ - a t * (((conj (a t)) ^ 2)⁻¹ * conj v) := by ring
  simpa only [div_eq_mul_inv, hcoef] using ha.fun_mul hi

/-- The real derivative of the $m$th integer power of the squared
projective coordinate. -/
theorem hasDerivAt_planeProjectiveRatio_zpow (m : ℤ) {a : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (ha : HasDerivAt a v t) (h0 : a t ≠ 0) :
    HasDerivAt (fun s ↦ (a s / conj (a s)) ^ m)
      ((m : ℂ) * (a t / conj (a t)) ^ (m - 1) *
        (v * (conj (a t))⁻¹ - a t * (((conj (a t)) ^ 2)⁻¹ * conj v))) t := by
  have hq := hasDerivAt_planeProjectiveRatio ha h0
  have hq0 : a t / conj (a t) ≠ 0 := div_ne_zero h0 ((map_ne_zero Complex.conjAe).2 h0)
  have hp := (hasDerivAt_zpow m _ (Or.inl hq0)).hasFDerivAt.restrictScalars ℝ
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using hp.comp_hasDerivAt t hq

end ClassicalFPP.SectionFour.RealPlane

