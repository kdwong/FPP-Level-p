import ClassicalFPP.SectionFiveQuaternionicComplexProjection
import ClassicalFPP.SectionFiveQuaternionicDefiningIrreducible

/-! The compact quaternionic direction action and the coefficient transition. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "W" => PiLp 2 (fun _ : Fin d ↦ ℍ)
local notation "H" => Lp ℍ 2 (endSphereMeasure E)
local notation "K" => endQuaternionUnitaryGroup d × unitary ℍ

def endQuaternionInverseRightRepresentation : Representation ℝ (unitary ℍ) E where
  toFun u := (endQuaternionRight u⁻¹).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro z
    apply endQuaternionTuple.injective
    apply PiLp.ext
    intro i
    simp
  map_mul' u v := by
    apply LinearMap.ext
    intro z
    change endQuaternionRight ((u * v)⁻¹) z =
      endQuaternionRight u⁻¹ (endQuaternionRight v⁻¹ z)
    rw [mul_inv_rev, endQuaternionRight_mul]

def endQuaternionTangentRepresentation : Representation ℝ K E :=
  endQuaternionDefiningRepresentation.noncommCoprod endQuaternionInverseRightRepresentation
    (fun A u ↦ by
      apply LinearMap.ext
      intro z
      exact endQuaternionUnitaryGroup_commute A u⁻¹ z)

@[simp] theorem endQuaternionTangentRepresentation_apply (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (z : E) :
    endQuaternionTangentRepresentation (A, u) z = A.val (endQuaternionRight u⁻¹ z) := rfl

def endQuaternionRightMultiply (z : E) : ℍ →ₗ[ℂ] W where
  toFun w := WithLp.toLp 2 (fun i ↦ endQuaternion z i * w)
  map_add' v w := by
    apply PiLp.ext
    intro i
    simp [mul_add]
  map_smul' c w := by
    apply PiLp.ext
    intro i
    simp [mul_assoc]

theorem endQuaternionRightMultiply_eq (z : E) (w : ℍ) :
    endQuaternionRightMultiply z w = endQuaternionTuple (endQuaternionScalarRight w z) := by
  apply PiLp.ext
  intro i
  simp [endQuaternionRightMultiply]

theorem endQuaternionRightMultiply_injective {z : E} (hz : z ≠ 0) :
    Function.Injective (endQuaternionRightMultiply z) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, endQuaternion z i ≠ 0 := by
    by_contra! h
    apply hz
    apply endQuaternionTuple.injective
    apply PiLp.ext
    intro i
    simpa using h i
  intro v w h
  exact mul_left_cancel₀ hi (congrArg (fun t : W ↦ t i) h)

theorem endQuaternionRightMultiply_covariant (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (z : E) (w : ℍ) :
    endQuaternionRightMultiply (endQuaternionTangentRepresentation (A, u) z) ((u : ℍ) * w) =
      endQuaternionComplexDefiningRepresentation (A, u) (endQuaternionRightMultiply z w) := by
  rw [endQuaternionRightMultiply_eq, endQuaternionRightMultiply_eq]
  change endQuaternionTuple (endQuaternionScalarRight ((u : ℍ) * w)
    (A.val (endQuaternionRight u⁻¹ z))) = endQuaternionTuple
      (A.val (endQuaternionTuple.symm (endQuaternionTuple (endQuaternionScalarRight w z))))
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply congrArg endQuaternionTuple
  have h := A.property ((u : ℍ) * w) (endQuaternionRight u⁻¹ z)
  change A.val _ = endQuaternionScalarRight _ _ at h
  rw [← h]
  apply congrArg A.val
  apply endQuaternionTuple.injective
  apply PiLp.ext
  intro i
  simp only [endQuaternionTuple_apply, endQuaternionScalarRight_apply, endQuaternionRight_apply]
  have hu : ((u⁻¹ : unitary ℍ) : ℍ) * (u : ℍ) = 1 :=
    congrArg Subtype.val (inv_mul_cancel u)
  calc
    (endQuaternion z i * (u⁻¹ : unitary ℍ)) * ((u : ℍ) * w) =
        endQuaternion z i * ((((u⁻¹ : unitary ℍ) : ℍ) * u) * w) := by simp only [mul_assoc]
    _ = endQuaternion z i * w := by rw [hu, one_mul]

variable [NeZero d]

def endQuaternionEndTransition (z : E) : ℍ →ₗ[ℂ] H :=
  endQuaternionComplexInsertion.comp (endQuaternionRightMultiply z)

theorem endQuaternionEndTransition_formula (z : E) (w : ℍ) :
    endQuaternionEndTransition z w =
      endQuaternionLp (endQuaternionRealCoefficient (endQuaternionScalarRight w z)) := by
  change endQuaternionComplexInsertion (endQuaternionRightMultiply z w) = _
  rw [endQuaternionRightMultiply_eq, endQuaternionComplexInsertion_real,
    LinearIsometryEquiv.symm_apply_apply, endQuaternionTypeEuclideanEquiv_coe]

theorem endQuaternionEndTransition_single (i : Fin d) (w : ℍ) :
    endQuaternionEndTransition (EuclideanSpace.single (i, 0) 1) w =
      endQuaternionCoefficient true i w := by
  rw [endQuaternionEndTransition_formula, endQuaternionRealCoefficient_toLp,
    endQuaternionInsertion_apply]
  simp only [endQuaternionScalarRight_apply, endQuaternion_single, ite_mul,
    one_mul, zero_mul, apply_ite, map_zero]
  simp

theorem endQuaternionEndTransition_mem (z : E) (w : ℍ) :
    endQuaternionEndTransition z w ∈ (endQuaternionComplexType (d := d)).toSubmodule :=
  ⟨endQuaternionRightMultiply z w, rfl⟩

theorem endQuaternionEndTransition_injective {z : E} (hz : z ≠ 0) :
    Function.Injective (endQuaternionEndTransition z) :=
  endQuaternionComplexInsertion_injective.comp (endQuaternionRightMultiply_injective hz)

theorem endQuaternionEndTransition_ne_zero {z : E} (hz : z ≠ 0) {w : ℍ} (hw : w ≠ 0) :
    endQuaternionEndTransition z w ≠ 0 := by
  intro h
  exact hw ((endQuaternionEndTransition_injective hz) (h.trans (map_zero _).symm))

theorem endQuaternionEndTransition_covariant (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (z : E) (w : ℍ) :
    endQuaternionComplexProductRepresentation (A, u) (endQuaternionEndTransition z w) =
      endQuaternionEndTransition (endQuaternionTangentRepresentation (A, u) z) ((u : ℍ) * w) := by
  change endQuaternionComplexProductRepresentation (A, u)
    (endQuaternionComplexInsertion (endQuaternionRightMultiply z w)) = _
  rw [endQuaternionComplexInsertion_covariant, ← endQuaternionRightMultiply_covariant]
  rfl

end ClassicalFPP.SectionFive
