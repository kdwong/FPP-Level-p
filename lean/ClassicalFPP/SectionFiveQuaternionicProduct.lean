import ClassicalFPP.SectionFiveQuaternionicLargeL2
import Mathlib.GroupTheory.NoncommCoprod

/-! The product compact action on the real quaternionic spherical space. -/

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
local notation "H" => Lp ℍ 2 (endSphereMeasure E)

theorem endQuaternionSphere_factors_commute (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (z : S) :
    endQuaternionLargeSphere A (endQuaternionSphereRight u z) =
      endQuaternionSphereRight u (endQuaternionLargeSphere A z) := by
  apply Subtype.ext
  change A.val.symm (endQuaternionRight u (z : E)) = endQuaternionRight u (A.val.symm (z : E))
  exact endQuaternionUnitaryGroup_commute (A⁻¹) u (z : E)

theorem endQuaternionLp_factors_commute (A : endQuaternionUnitaryGroup d) (u : unitary ℍ) :
    (endQuaternionLargeLpAction A).comp (endQuaternionLpCompactAction u) =
      (endQuaternionLpCompactAction u).comp (endQuaternionLargeLpAction A) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hp := (endQuaternionLargeSphere_preserving A).quasiMeasurePreserving.ae
    (endQuaternionLpCompactAction_ae u f)
  have hq := (endQuaternionSphereRight_preserving u).quasiMeasurePreserving.ae
    (endQuaternionLargeLpAction_ae A f)
  filter_upwards [endQuaternionLargeLpAction_ae A (endQuaternionLpCompactAction u f), hp,
    endQuaternionLpCompactAction_ae u (endQuaternionLargeLpAction A f), hq] with z h1 h2 h3 h4
  change (endQuaternionLargeLpAction A (endQuaternionLpCompactAction u f)) z =
    (endQuaternionLpCompactAction u (endQuaternionLargeLpAction A f)) z
  simp only [Function.comp_apply] at h1 h2 h3 h4
  rw [h1, h2, h3, h4, endQuaternionSphere_factors_commute]

def endQuaternionProductRepresentation :
    Representation ℝ (endQuaternionUnitaryGroup d × unitary ℍ) H :=
  endQuaternionLargeLpRepresentation.noncommCoprod endQuaternionLpCompactRepresentation
    (fun A u ↦ by
      change (endQuaternionLargeLpAction A).toLinearMap.comp
          (endQuaternionLpCompactAction u).toLinearMap =
        (endQuaternionLpCompactAction u).toLinearMap.comp (endQuaternionLargeLpAction A).toLinearMap
      exact congrArg ContinuousLinearMap.toLinearMap (endQuaternionLp_factors_commute A u))

@[simp] theorem endQuaternionProductRepresentation_apply (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (f : H) :
    endQuaternionProductRepresentation (A, u) f =
      endQuaternionLargeLpAction A (endQuaternionLpCompactAction u f) := rfl

theorem endQuaternionProductRepresentation_ae (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (f : H) :
    endQuaternionProductRepresentation (A, u) f =ᵐ[endSphereMeasure E]
      fun z ↦ (u : ℍ) * f (endQuaternionSphereRight u (endQuaternionLargeSphere A z)) := by
  have hp := (endQuaternionLargeSphere_preserving A).quasiMeasurePreserving.ae
    (endQuaternionLpCompactAction_ae u f)
  filter_upwards [endQuaternionLargeLpAction_ae A (endQuaternionLpCompactAction u f), hp]
    with z h1 h2
  change (endQuaternionLargeLpAction A (endQuaternionLpCompactAction u f)) z = _
  simpa only [Function.comp_apply] using h1.trans h2

theorem endQuaternionProductRepresentation_norm (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (f : H) : ‖endQuaternionProductRepresentation (A, u) f‖ = ‖f‖ := by
  rw [endQuaternionProductRepresentation_apply, endQuaternionLargeLpAction_norm,
    endQuaternionLpCompactAction_norm]

variable [NeZero d]

theorem endQuaternionProductRepresentation_toLp (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (f : C(S, ℍ)) :
    endQuaternionProductRepresentation (A, u) (endQuaternionLp f) =
      endQuaternionLp (endQuaternionLargeAction A (endQuaternionCompactAction u f)) := by
  rw [endQuaternionProductRepresentation_apply, endQuaternionLpCompactAction_toLp,
    endQuaternionLargeLpAction_toLp]

theorem endQuaternionProductRepresentation_coefficient (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (v : E) :
    endQuaternionProductRepresentation (A, u) (endQuaternionLp (endQuaternionRealCoefficient v)) =
      endQuaternionLp (endQuaternionRealCoefficient (A.val v)) := by
  have hv : endQuaternionLp (endQuaternionRealCoefficient v) ∈ endQuaternionType d := by
    rw [endQuaternionRealCoefficient_toLp]
    exact ⟨fun i ↦ endQuaternion v i, rfl⟩
  rw [endQuaternionProductRepresentation_apply, endQuaternionLpCompactAction_fixed u _ hv,
    endQuaternionLargeLpAction_coefficient]

theorem endQuaternionProductRepresentation_const (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (w : ℍ) :
    endQuaternionProductRepresentation (A, u) (endQuaternionLp (ContinuousMap.const S w)) =
      endQuaternionLp (ContinuousMap.const S ((u : ℍ) * w)) := by
  rw [endQuaternionProductRepresentation_apply, endQuaternionLpCompactAction_toLp,
    endQuaternionCompactAction_const, endQuaternionLargeLpAction_toLp]
  rfl

def endQuaternionProductType : Subrepresentation (endQuaternionProductRepresentation (d := d)) where
  toSubmodule := endQuaternionType d
  apply_mem_toSubmodule g {f} hf := by
    change endQuaternionLargeLpAction g.1 (endQuaternionLpCompactAction g.2 f) ∈ endQuaternionType d
    rw [endQuaternionLpCompactAction_fixed g.2 f hf]
    exact endQuaternionLargeLpAction_mem g.1 f hf

def endQuaternionProductDefiningRepresentation :
    Representation ℝ (endQuaternionUnitaryGroup d × unitary ℍ) E :=
  endQuaternionDefiningRepresentation.comp (MonoidHom.fst (endQuaternionUnitaryGroup d) (unitary ℍ))

def endQuaternionProductTypeEquiv :
    (endQuaternionProductDefiningRepresentation (d := d)).Equiv
      (endQuaternionProductType (d := d)).toRepresentation where
  toLinearEquiv := endQuaternionTypeEuclideanEquiv
  isIntertwining' g := by
    obtain ⟨A, u⟩ := g
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (endQuaternionTypeEuclideanEquiv (A.val v) : H) =
      endQuaternionProductRepresentation (A, u) (endQuaternionTypeEuclideanEquiv v : H)
    simp only [endQuaternionTypeEuclideanEquiv_coe, endQuaternionProductRepresentation_coefficient]

end ClassicalFPP.SectionFive
