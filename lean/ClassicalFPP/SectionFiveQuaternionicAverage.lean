import ClassicalFPP.SectionFiveQuaternionicInducedCompact
import Mathlib.Tactic.FinCases

/-! Quaternionic averaging isolates the conjugate-coordinate component. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

theorem endQuaternionBasis_normSq (r : Fin 4) : Quaternion.normSq (endQuaternionBasis r) = 1 := by
  fin_cases r <;> norm_num [endQuaternionBasis, Fin.ext_iff, Quaternion.normSq_def']

def endQuaternionBasisUnit (r : Fin 4) : unitary ℍ :=
  ⟨endQuaternionBasis r, by
    constructor <;> simp only [Quaternion.star_mul_self, Quaternion.self_mul_star,
      endQuaternionBasis_normSq, Quaternion.coe_one]⟩

@[simp] theorem endQuaternionBasisUnit_coe (r : Fin 4) :
    (endQuaternionBasisUnit r : ℍ) = endQuaternionBasis r := rfl

theorem endQuaternionBasis_variation_sum (a b : ℝ) (Q w : ℍ) :
    (∑ r : Fin 4, ((a • (star (endQuaternionBasis r) * Q)) +
      b • (star Q * endQuaternionBasis r)) * (star (endQuaternionBasis r) * w)) =
        (-2 * a + 4 * b) • (star Q * w) := by
  simp only [Fin.sum_univ_four]
  ext <;> simp [endQuaternionBasis, Fin.ext_iff, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "S" => sphere (0 : E) 1

theorem endQuaternionRealCoefficient_axis (i : Fin d) :
    endQuaternionRealCoefficient (EuclideanSpace.single (i, 0) 1) =
      star (endQuaternionContinuous i) := by
  apply ContinuousMap.ext
  intro ζ
  simp [endQuaternionRealCoefficient, endQuaternion_single, mul_ite]

theorem endQuaternionDiagonal_coordinate (u : Fin d → unitary ℍ) (z : E) (i : Fin d) :
    endQuaternion ((endQuaternionDiagonal u).val z) i = (u i : ℍ) * endQuaternion z i := by
  simpa [endQuaternionComplexDefiningRepresentation, endQuaternionComplexDefiningAction] using!
    endQuaternionDiagonal_apply u (endQuaternionTuple z) i

theorem endQuaternionDiagonal_inverse_coordinate (u : Fin d → unitary ℍ) (z : E) (i : Fin d) :
    endQuaternion ((endQuaternionDiagonal u).val.symm z) i = star (u i : ℍ) * endQuaternion z i := by
  have h := endQuaternionDiagonal_coordinate u ((endQuaternionDiagonal u).val.symm z) i
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  simpa only [← mul_assoc, Unitary.coe_star_mul_self, one_mul] using!
    (congrArg (fun a : ℍ ↦ star (u i : ℍ) * a) h).symm

variable [NeZero d]

theorem endQuaternionEndVariation_average (x : ℝ) (i : Fin d) (w : ℍ) :
    (∑ r : Fin 4, endQuaternionLargeAction (endQuaternionDiagonal (fun _ ↦ endQuaternionBasisUnit r))
      (endQuaternionEndVariation x (EuclideanSpace.single (i, 0) 1 : E)
        (star (endQuaternionBasis r) * w))) =
          (2 * (x + d - 1)) • (star (endQuaternionContinuous i) * ContinuousMap.const S w) := by
  apply ContinuousMap.ext
  intro ζ
  simp only [ContinuousMap.sum_apply, endQuaternionLargeAction_apply,
    endQuaternionEndVariation, endQuaternionRealCoefficient_axis, star_star,
    ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.star_apply, ContinuousMap.const_apply, endQuaternionContinuous, ContinuousMap.coe_mk,
    endQuaternionLargeSphere_coe, endQuaternionDiagonal_inverse_coordinate,
    endQuaternionBasisUnit_coe, star_mul, star_star]
  have h := endQuaternionBasis_variation_sum (x + d + 1) (x + d) (endQuaternion (ζ : E) i) w
  have hc : -2 * (x + d + 1) + 4 * (x + d) = 2 * (x + d - 1) := by ring
  simpa only [hc] using! h

end ClassicalFPP.SectionFive
