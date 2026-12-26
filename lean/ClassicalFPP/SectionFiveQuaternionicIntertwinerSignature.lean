import ClassicalFPP.SectionFiveQuaternionicIntertwiner

/-! The actual normalized intertwining pairing on the two end types. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable (m : ℕ) (x : ℝ)
local notation "E" => EuclideanSpace ℝ (Fin (m + 1) × Fin 4)
local notation "S" => sphere (0 : E) 1
local notation "W" => PiLp 2 (fun _ : Fin (m + 1) ↦ ℍ)

variable (J : (endQuaternionInducedRepresentation (d := m + 1) x).IntertwiningMap
  (endQuaternionInducedRepresentation (-x)))

theorem endQuaternionIntertwiner_constant_pairing
    (h0 : ∀ w, J (ContinuousMap.const S w) = ContinuousMap.const S w) (w : ℍ) :
    ⟪endQuaternionLp (ContinuousMap.const S w),
      endQuaternionLp (J (ContinuousMap.const S w))⟫_ℝ = ‖w‖ ^ 2 := by
  rw [h0, real_inner_self_eq_norm_sq]
  change ‖endQuaternionConstant (d := m + 1) w‖ ^ 2 = ‖w‖ ^ 2
  rw [endQuaternionConstant_norm]

theorem endQuaternionIntertwiner_constant_positive
    (h0 : ∀ w, J (ContinuousMap.const S w) = ContinuousMap.const S w) {w : ℍ} (hw : w ≠ 0) :
    0 < ⟪endQuaternionLp (ContinuousMap.const S w),
      endQuaternionLp (J (ContinuousMap.const S w))⟫_ℝ := by
  rw [endQuaternionIntertwiner_constant_pairing m x J h0]
  exact sq_pos_of_pos (norm_pos_iff.mpr hw)

theorem endQuaternionIntertwiner_coefficient_pairing (hJ : Continuous J)
    (h0 : ∀ w, J (ContinuousMap.const S w) = ContinuousMap.const S w)
    (hx : x + m ≠ 0) (v : W) :
    ⟪endQuaternionLp (endQuaternionComplexCoefficient v),
      endQuaternionLp (J (endQuaternionComplexCoefficient v))⟫_ℝ =
        ((m - x) / (m + x)) * ‖endQuaternionLp (endQuaternionComplexCoefficient v)‖ ^ 2 := by
  rw [endQuaternionIntertwiner_coefficient_scalar m x J hJ h0 hx,
    map_smul, real_inner_smul_right, real_inner_self_eq_norm_sq]

theorem endQuaternionIntertwiner_coefficient_negative (hJ : Continuous J)
    (h0 : ∀ w, J (ContinuousMap.const S w) = ContinuousMap.const S w)
    (hx : (m : ℝ) < x) {v : W} (hv : v ≠ 0) :
    ⟪endQuaternionLp (endQuaternionComplexCoefficient v),
      endQuaternionLp (J (endQuaternionComplexCoefficient v))⟫_ℝ < 0 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx0 : x + m ≠ 0 := by linarith
  rw [endQuaternionIntertwiner_coefficient_pairing m x J hJ h0 hx0]
  have hc : ((m : ℝ) - x) / (m + x) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hv0 : endQuaternionLp (endQuaternionComplexCoefficient v) ≠ 0 := by
    change endQuaternionComplexInsertion v ≠ 0
    intro h
    apply hv
    apply endQuaternionComplexInsertion_injective
    simpa only [map_zero] using h
  exact mul_neg_of_neg_of_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv0))

end ClassicalFPP.SectionFive
