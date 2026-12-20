import ClassicalFPP.SectionFiveQuaternionicCompact
import Mathlib.RepresentationTheory.Basic

/-! The real representation of the unit quaternions on spherical sections. -/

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

theorem endQuaternionRight_mul (u v : unitary ℍ) (z : E) :
    endQuaternionRight (u * v) z = endQuaternionRight v (endQuaternionRight u z) := by
  apply endQuaternionTuple.injective
  apply PiLp.ext
  intro i
  simp [mul_assoc]

@[simp] theorem endQuaternionSphereRight_one (z : S) :
    endQuaternionSphereRight 1 z = z := by
  apply Subtype.ext
  apply endQuaternionTuple.injective
  apply PiLp.ext
  intro i
  simp

theorem endQuaternionSphereRight_mul (u v : unitary ℍ) (z : S) :
    endQuaternionSphereRight (u * v) z = endQuaternionSphereRight v (endQuaternionSphereRight u z) := by
  apply Subtype.ext
  apply endQuaternionTuple.injective
  apply PiLp.ext
  intro i
  simp [mul_assoc]

theorem endQuaternionCompactAction_one :
    endQuaternionCompactAction (d := d) 1 = LinearMap.id := by
  apply LinearMap.ext
  intro f
  apply ContinuousMap.ext
  intro z
  simp

theorem endQuaternionCompactAction_mul (u v : unitary ℍ) :
    endQuaternionCompactAction (d := d) (u * v) =
      (endQuaternionCompactAction u).comp (endQuaternionCompactAction v) := by
  apply LinearMap.ext
  intro f
  apply ContinuousMap.ext
  intro z
  simp [endQuaternionSphereRight_mul, mul_assoc]

def endQuaternionCompactRepresentation : Representation ℝ (unitary ℍ) C(S, ℍ) where
  toFun := endQuaternionCompactAction
  map_one' := endQuaternionCompactAction_one
  map_mul' := endQuaternionCompactAction_mul

end ClassicalFPP.SectionFive
