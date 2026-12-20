import ClassicalFPP.SectionFiveQuaternionicProjection
import ClassicalFPP.SectionFiveQuaternionicMultiplier

/-! Nonvanishing of the projected quaternionic end multiplier. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "S" => sphere (0 : E) 1

theorem endQuaternionCoefficient_inner (i : Fin d) (w : ℍ) :
    ⟪endQuaternionCoefficient true i w, endQuaternionCoefficient true i w⟫_ℝ =
      (d : ℝ)⁻¹ * Quaternion.normSq w := by
  simp only [endQuaternionCoefficient_apply, ↓reduceIte, endQuaternionLp_inner]
  change (∫ z : S, inner ℝ (star (endQuaternion z i) * w)
    (star (endQuaternion z i) * w) ∂endSphereMeasure E) = _
  simp only [Quaternion.inner_self, map_mul, Quaternion.normSq_star]
  rw [integral_mul_const, endQuaternion_normSq_moment]

theorem endQuaternionCoefficient_ne_zero (i : Fin d) (w : ℍ) (hw : w ≠ 0) :
    endQuaternionCoefficient true i w ≠ 0 := by
  intro h
  have hm := endQuaternionCoefficient_inner i w
  rw [h, inner_zero_left] at hm
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  exact (mul_ne_zero (inv_ne_zero hd) (Quaternion.normSq_ne_zero.mpr hw)) hm.symm

theorem endQuaternion_projected_multiplier_ne_zero (x : ℝ) (hx : 0 < x)
    (i : Fin d) (w : ℍ) (hw : w ≠ 0) :
    (endQuaternionType d).starProjection
      (((x + d + 1) • endQuaternionCoefficient false i w) +
        (x + d) • endQuaternionCoefficient true i w) ≠ 0 := by
  rw [endQuaternion_projected_multiplier]
  apply smul_ne_zero _ (endQuaternionCoefficient_ne_zero i w hw)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  exact ne_of_gt (by linarith : (0 : ℝ) < (x + d - 1) / 2)

end ClassicalFPP.SectionFive
