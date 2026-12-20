import ClassicalFPP.SectionFiveQuaternionicType
import Mathlib.Analysis.CStarAlgebra.Unitary.Maps

/-! The compact quaternionic action at an end. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "S" => sphere (0 : E) 1

def endQuaternionTuple : E ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin d ↦ ℍ) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sigmaEquivProd (Fin d) (Fin 4)).symm).trans
    ((LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin d) (_ : Fin 4) ↦ ℝ)).trans
      (LinearIsometryEquiv.piLpCongrRight 2 (fun _ ↦ Quaternion.linearIsometryEquivTuple.symm)))

@[simp] theorem endQuaternionTuple_apply (z : E) (i : Fin d) :
    endQuaternionTuple z i = endQuaternion z i := rfl

def endQuaternionRight (u : unitary ℍ) : E ≃ₗᵢ[ℝ] E :=
  endQuaternionTuple.trans
    ((LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin d ↦ Unitary.mulRight ℝ u)).trans
      endQuaternionTuple.symm)

@[simp] theorem endQuaternionRight_apply (u : unitary ℍ) (z : E) (i : Fin d) :
    endQuaternion (endQuaternionRight u z) i = endQuaternion z i * (u : ℍ) := by
  rw [← endQuaternionTuple_apply, ← endQuaternionTuple_apply]
  simp [endQuaternionRight]

def endQuaternionSphereRight (u : unitary ℍ) : S ≃ₜ S :=
  endSphereEquiv (endQuaternionRight u)

@[simp] theorem endQuaternionSphereRight_apply (u : unitary ℍ) (z : S) (i : Fin d) :
    endQuaternion (endQuaternionSphereRight u z) i = endQuaternion z i * (u : ℍ) := by
  simp only [endQuaternionSphereRight, endSphereEquiv_coe, endQuaternionRight_apply]

theorem endQuaternionSphereRight_preserving (u : unitary ℍ) :
    MeasurePreserving (endQuaternionSphereRight u) (endSphereMeasure E) (endSphereMeasure E) :=
  endSphereMeasure_preserving (endQuaternionRight u)

def endQuaternionCompactAction (u : unitary ℍ) : C(S, ℍ) →ₗ[ℝ] C(S, ℍ) :=
  (ContinuousLinearMap.compLeftContinuous ℝ S
    (Unitary.mulLeft ℝ ℍ u).toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap.comp
    (ContinuousMap.compCLM ℝ ℍ
      ⟨endQuaternionSphereRight u, (endQuaternionSphereRight u).continuous⟩).toLinearMap

@[simp] theorem endQuaternionCompactAction_apply (u : unitary ℍ) (f : C(S, ℍ)) (z : S) :
    endQuaternionCompactAction u f z = (u : ℍ) * f (endQuaternionSphereRight u z) := rfl

theorem endQuaternionCompactAction_const (u : unitary ℍ) (w : ℍ) :
    endQuaternionCompactAction u (ContinuousMap.const S w) =
      ContinuousMap.const S ((u : ℍ) * w) := rfl

theorem endQuaternionCompactAction_conjugate [NeZero d] (u : unitary ℍ) (i : Fin d) (w : ℍ) :
    endQuaternionCompactAction u (star (endQuaternionContinuous i) * ContinuousMap.const S w) =
      star (endQuaternionContinuous i) * ContinuousMap.const S w := by
  apply ContinuousMap.ext
  intro z
  simp [endQuaternionContinuous, star_mul, ← mul_assoc]

end ClassicalFPP.SectionFive
