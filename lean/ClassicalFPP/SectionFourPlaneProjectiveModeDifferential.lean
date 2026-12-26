import ClassicalFPP.SectionFourPlaneProjectiveDifferential
import ClassicalFPP.SectionFourPlaneProjectiveModes

/-! Derivatives of the actual projective action on the even Laurent modes. -/

noncomputable section

open scoped ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "G" => Matrix.GeneralLinearGroup (Fin 2) ℝ

private local instance : FiniteDimensional ℝ ℂ := Module.Finite.of_basis Complex.basisOneI

private theorem planeProjectiveCircleMap_sq (g : G) (u : Circle) :
    (planeProjectiveCircleMap g u : ℂ) ^ 2 = planeRealLinear g u / conj (planeRealLinear g u) := by
  let T := (planeRealLinear g).toContinuousLinearMap
  have hT : ∀ v : Circle, T (v : ℂ) ≠ 0 := planeRealLinear_ne_zero g
  calc
    _ = (‖T (u : ℂ)‖⁻¹ • T (u : ℂ)) ^ 2 :=
      congrArg (fun z : ℂ ↦ z ^ 2) (planeProjectiveCircleMap_coe g u)
    _ = planeProjectiveSquare T u := (planeProjectiveSquare_apply T hT u).symm
    _ = _ := planeProjectiveSquare_apply_eq_div T hT u

/-- On a mode the actual projective action is the difference of the
corresponding powers of the projective ratio at $u$ and at $1$. -/
theorem planeProjectiveMode_action_ratio (g : G) (m : ℤ) (u : Circle) :
    (planeProjectiveFunctionRepresentation g (planeProjectiveMode m)).val u =
      (planeRealLinear g⁻¹ u / conj (planeRealLinear g⁻¹ u)) ^ m -
      (planeRealLinear g⁻¹ 1 / conj (planeRealLinear g⁻¹ 1)) ^ m := by
  rw [planeProjectiveFunctionRepresentation_apply, planeProjectiveMode_apply,
    planeProjectiveMode_apply, zpow_mul, zpow_mul]
  simp only [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, planeProjectiveCircleMap_sq]
  abel

/-- The derivative of the projective ratio to the $m$th power at a unit
vector, with velocity $\alpha u+\beta\bar u$. -/
theorem hasDerivAt_planeProjectiveRatio_zpow_of_circle (m : ℤ) (u : Circle)
    (α β : ℂ) {a : ℝ → ℂ} (h : a 0 = u)
    (ha : HasDerivAt a (α * (u : ℂ) + β * conj (u : ℂ)) 0) :
    HasDerivAt (fun t ↦ (a t / conj (a t)) ^ m)
      ((m : ℂ) * ((α - conj α) * (u : ℂ) ^ (2 * m) +
        β * (u : ℂ) ^ (2 * (m - 1)) - conj β * (u : ℂ) ^ (2 * (m + 1)))) 0 := by
  have hu : (u : ℂ) ≠ 0 := u.coe_ne_zero
  have hv := hasDerivAt_planeProjectiveRatio_zpow m ha (by rw [h]; exact hu)
  rw [h] at hv
  have hc : conj (u : ℂ) = (u : ℂ)⁻¹ := by rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  have hs : (u : ℂ) / conj (u : ℂ) = (u : ℂ) ^ 2 := by
    rw [hc, div_inv_eq_mul, pow_two]
  have he (k : ℤ) : ((u : ℂ) ^ (2 : ℕ)) ^ k = (u : ℂ) ^ (2 * k) := by
    rw [zpow_mul]
    rfl
  apply hv.congr_deriv
  rw [hs, ← he m, ← he (m - 1), ← he (m + 1), zpow_sub₀ (pow_ne_zero _ hu),
    zpow_add₀ (pow_ne_zero _ hu), zpow_one]
  simp only [map_add, map_mul, map_inv₀, hc, inv_inv, inv_pow, div_eq_mul_inv]
  field_simp [hu] <;> ring

/-- Evaluation of the orbit derivative uses the velocity of the inverse
curve. The same coefficient multiplies the three neighboring based
modes simultaneously at every point of the circle. -/
theorem hasDerivAt_planeProjectiveMode_eval (m : ℤ) (g : ℝ → G) (hg : g 0 = 1)
    (α β : ℂ) (hd : ∀ u : Circle,
      HasDerivAt (fun t ↦ planeRealLinear (g t)⁻¹ u)
        (α * (u : ℂ) + β * conj (u : ℂ)) 0) (u : Circle) :
    HasDerivAt (fun t ↦ (planeProjectiveFunctionRepresentation (g t) (planeProjectiveMode m)).val u)
      ((((m : ℂ) • ((α - conj α) • planeProjectiveMode m +
        β • planeProjectiveMode (m - 1) - conj β • planeProjectiveMode (m + 1))) :
          planeBasedEvenFunctions).val u) 0 := by
  have h0 (v : Circle) : planeRealLinear (g 0)⁻¹ v = v := by
    rw [hg, inv_one]
    change (Matrix.GeneralLinearGroup.toLin' Complex.basisOneI (1 : G)).val (v : ℂ) = v
    rw [map_one]
    rfl
  have dh := (hasDerivAt_planeProjectiveRatio_zpow_of_circle m u α β (h0 u) (hd u)).sub
    (hasDerivAt_planeProjectiveRatio_zpow_of_circle m 1 α β (h0 1) (hd 1))
  rw [show (fun t ↦ (planeProjectiveFunctionRepresentation (g t) (planeProjectiveMode m)).val u) =
    _ from funext fun t ↦ planeProjectiveMode_action_ratio (g t) m u]
  refine dh.congr_deriv ?_
  change _ = (m : ℂ) * ((α - conj α) * (planeProjectiveMode m).val u +
    β * (planeProjectiveMode (m - 1)).val u - conj β * (planeProjectiveMode (m + 1)).val u)
  simp only [planeProjectiveMode_apply, Circle.coe_one, one_zpow]
  ring

end ClassicalFPP.SectionFour.RealPlane

