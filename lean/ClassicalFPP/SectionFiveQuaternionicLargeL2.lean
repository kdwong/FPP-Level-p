import ClassicalFPP.SectionFiveQuaternionicLargeCompact
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Intertwining

/-! The defining compact quaternionic representation in the real L² space. -/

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

@[simp] theorem endQuaternionLargeSphere_one (z : S) : endQuaternionLargeSphere 1 z = z := rfl

theorem endQuaternionLargeSphere_mul (A B : endQuaternionUnitaryGroup d) (z : S) :
    endQuaternionLargeSphere (A * B) z = endQuaternionLargeSphere B (endQuaternionLargeSphere A z) := rfl

def endQuaternionLargeLpAction (A : endQuaternionUnitaryGroup d) : H →L[ℝ] H :=
  (Lp.compMeasurePreservingₗᵢ ℝ (endQuaternionLargeSphere A)
    (endQuaternionLargeSphere_preserving A)).toContinuousLinearMap

theorem endQuaternionLargeLpAction_ae (A : endQuaternionUnitaryGroup d) (f : H) :
    endQuaternionLargeLpAction A f =ᵐ[endSphereMeasure E] f ∘ endQuaternionLargeSphere A :=
  Lp.coeFn_compMeasurePreserving f (endQuaternionLargeSphere_preserving A)

theorem endQuaternionLargeLpAction_norm (A : endQuaternionUnitaryGroup d) (f : H) :
    ‖endQuaternionLargeLpAction A f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (endQuaternionLargeSphere_preserving A)

theorem endQuaternionLargeLpAction_one :
    endQuaternionLargeLpAction (d := d) 1 = ContinuousLinearMap.id ℝ H := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [endQuaternionLargeLpAction_ae 1 f] with z hz
  simpa using hz

theorem endQuaternionLargeLpAction_mul (A B : endQuaternionUnitaryGroup d) :
    endQuaternionLargeLpAction (A * B) = (endQuaternionLargeLpAction A).comp
      (endQuaternionLargeLpAction B) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hp := (endQuaternionLargeSphere_preserving A).quasiMeasurePreserving.ae
    (endQuaternionLargeLpAction_ae B f)
  filter_upwards [endQuaternionLargeLpAction_ae (A * B) f,
    endQuaternionLargeLpAction_ae A (endQuaternionLargeLpAction B f), hp] with z h1 h2 h3
  change (endQuaternionLargeLpAction (A * B) f) z =
    (endQuaternionLargeLpAction A (endQuaternionLargeLpAction B f)) z
  simp only [Function.comp_apply] at h1 h2 h3
  rw [h1, h2, h3, endQuaternionLargeSphere_mul]

def endQuaternionLargeLpRepresentation : Representation ℝ (endQuaternionUnitaryGroup d) H where
  toFun A := (endQuaternionLargeLpAction A).toLinearMap
  map_one' := congrArg ContinuousLinearMap.toLinearMap endQuaternionLargeLpAction_one
  map_mul' A B := congrArg ContinuousLinearMap.toLinearMap (endQuaternionLargeLpAction_mul A B)

variable [NeZero d]

theorem endQuaternionLargeLpAction_toLp (A : endQuaternionUnitaryGroup d) (f : C(S, ℍ)) :
    endQuaternionLargeLpAction A (endQuaternionLp f) =
      endQuaternionLp (endQuaternionLargeAction A f) := by
  apply Lp.ext
  have hp := (endQuaternionLargeSphere_preserving A).quasiMeasurePreserving.ae
    (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := endSphereMeasure E) f)
  filter_upwards [endQuaternionLargeLpAction_ae A (endQuaternionLp f), hp,
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := endSphereMeasure E)
      (endQuaternionLargeAction A f)] with z hl hf hr
  simp only [endQuaternionLp] at *
  rw [hl, hr, Function.comp_apply, hf]
  rfl

theorem endQuaternionLargeLpAction_coefficient (A : endQuaternionUnitaryGroup d) (v : E) :
    endQuaternionLargeLpAction A (endQuaternionLp (endQuaternionRealCoefficient v)) =
      endQuaternionLp (endQuaternionRealCoefficient (A.val v)) := by
  rw [endQuaternionLargeLpAction_toLp, endQuaternionLargeAction_coefficient]

theorem endQuaternionLargeLpAction_mem (A : endQuaternionUnitaryGroup d) (f : H)
    (hf : f ∈ endQuaternionType d) : endQuaternionLargeLpAction A f ∈ endQuaternionType d := by
  obtain ⟨v, hv⟩ := (endQuaternionTypeEuclideanEquiv (d := d)).surjective ⟨f, hf⟩
  have he : endQuaternionLp (endQuaternionRealCoefficient v) = f := by
    simpa only [endQuaternionTypeEuclideanEquiv_coe] using congrArg Subtype.val hv
  rw [← he, endQuaternionLargeLpAction_coefficient, endQuaternionRealCoefficient_toLp]
  exact ⟨fun i ↦ endQuaternion (A.val v) i, rfl⟩

def endQuaternionLargeType : Subrepresentation (endQuaternionLargeLpRepresentation (d := d)) where
  toSubmodule := endQuaternionType d
  apply_mem_toSubmodule A {f} hf := endQuaternionLargeLpAction_mem A f hf

def endQuaternionLargeTypeEquiv :
    (endQuaternionDefiningRepresentation (d := d)).Equiv
      (endQuaternionLargeType (d := d)).toRepresentation where
  toLinearEquiv := endQuaternionTypeEuclideanEquiv
  isIntertwining' A := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (endQuaternionTypeEuclideanEquiv (A.val v) : H) =
      endQuaternionLargeLpAction A (endQuaternionTypeEuclideanEquiv v : H)
    simp only [endQuaternionTypeEuclideanEquiv_coe, endQuaternionLargeLpAction_coefficient]

end ClassicalFPP.SectionFive
