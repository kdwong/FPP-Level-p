import ClassicalFPP.SectionFiveQuaternionicLinear

/-! The defining compact quaternionic action on spherical coefficients. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion

set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "S" => sphere (0 : E) 1

def endQuaternionLargeSphere (A : endQuaternionUnitaryGroup d) : S ≃ₜ S :=
  endSphereEquiv A.val.symm

@[simp] theorem endQuaternionLargeSphere_coe (A : endQuaternionUnitaryGroup d) (z : S) :
    (endQuaternionLargeSphere A z : E) = A.val.symm z := rfl

theorem endQuaternionLargeSphere_preserving (A : endQuaternionUnitaryGroup d) :
    MeasurePreserving (endQuaternionLargeSphere A) (endSphereMeasure E) (endSphereMeasure E) :=
  endSphereMeasure_preserving A.val.symm

def endQuaternionLargeAction (A : endQuaternionUnitaryGroup d) : C(S, ℍ) →ₗ[ℝ] C(S, ℍ) :=
  (ContinuousMap.compCLM ℝ ℍ ⟨endQuaternionLargeSphere A,
    (endQuaternionLargeSphere A).continuous⟩).toLinearMap

@[simp] theorem endQuaternionLargeAction_apply (A : endQuaternionUnitaryGroup d)
    (f : C(S, ℍ)) (z : S) : endQuaternionLargeAction A f z = f (endQuaternionLargeSphere A z) := rfl

theorem endQuaternionLargeSphere_one (z : S) :
    endQuaternionLargeSphere (1 : endQuaternionUnitaryGroup d) z = z := by
  apply Subtype.ext
  rw [endQuaternionLargeSphere_coe]
  rfl

theorem endQuaternionLargeSphere_mul (A B : endQuaternionUnitaryGroup d) (z : S) :
    endQuaternionLargeSphere (A * B) z =
      endQuaternionLargeSphere B (endQuaternionLargeSphere A z) := by
  apply Subtype.ext
  simp only [endQuaternionLargeSphere_coe]
  rfl

theorem endQuaternionLargeAction_one (f : C(S, ℍ)) :
    endQuaternionLargeAction (1 : endQuaternionUnitaryGroup d) f = f :=
  ContinuousMap.ext fun z ↦ (endQuaternionLargeAction_apply _ f z).trans
    (congrArg f (endQuaternionLargeSphere_one z))

theorem endQuaternionLargeAction_mul (A B : endQuaternionUnitaryGroup d) (f : C(S, ℍ)) :
    endQuaternionLargeAction (A * B) f = endQuaternionLargeAction A (endQuaternionLargeAction B f) := by
  refine ContinuousMap.ext fun z ↦ ?_
  rw [endQuaternionLargeAction_apply, endQuaternionLargeAction_apply,
    endQuaternionLargeAction_apply, endQuaternionLargeSphere_mul]

def endQuaternionLargeRepresentation : Representation ℝ (endQuaternionUnitaryGroup d) C(S, ℍ) where
  toFun := endQuaternionLargeAction
  map_one' := LinearMap.ext endQuaternionLargeAction_one
  map_mul' A B := LinearMap.ext (endQuaternionLargeAction_mul A B)

def endQuaternionDefiningRepresentation : Representation ℝ (endQuaternionUnitaryGroup d) E where
  toFun A := A.val.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

variable [NeZero d]

def endQuaternionRealCoefficient (v : E) : C(S, ℍ) :=
  ∑ i, star (endQuaternionContinuous i) * ContinuousMap.const S (endQuaternion v i)

omit [NeZero d] in
@[simp] theorem endQuaternionRealCoefficient_apply (v : E) (z : S) :
    endQuaternionRealCoefficient v z = endQuaternionHermitian z v := by
  simp [endQuaternionRealCoefficient, endQuaternionHermitian, endQuaternionContinuous]

theorem endQuaternionRealCoefficient_toLp (v : E) :
    endQuaternionLp (endQuaternionRealCoefficient v) =
      endQuaternionInsertion (fun i ↦ endQuaternion v i) := by
  simp [endQuaternionRealCoefficient, endQuaternionInsertion_apply, map_sum]

omit [NeZero d] in
theorem endQuaternionLargeAction_coefficient (A : endQuaternionUnitaryGroup d) (v : E) :
    endQuaternionLargeAction A (endQuaternionRealCoefficient v) =
      endQuaternionRealCoefficient (A.val v) := by
  apply ContinuousMap.ext
  intro z
  simp only [endQuaternionLargeAction_apply, endQuaternionRealCoefficient_apply,
    endQuaternionLargeSphere_coe]
  exact endQuaternionHermitian_move A z v

def endQuaternionTypeEuclideanEquiv : E ≃ₗ[ℝ] endQuaternionType d :=
  endQuaternionTuple.toLinearEquiv.trans
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℍ)).trans endQuaternionTypeEquiv)

@[simp] theorem endQuaternionTypeEuclideanEquiv_coe (v : E) :
    (endQuaternionTypeEuclideanEquiv v : Lp ℍ 2 (endSphereMeasure E)) =
      endQuaternionLp (endQuaternionRealCoefficient v) := by
  rw [endQuaternionRealCoefficient_toLp]
  rfl

end ClassicalFPP.SectionFive
