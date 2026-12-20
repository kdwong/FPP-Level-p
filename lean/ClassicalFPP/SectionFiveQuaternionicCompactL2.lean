import ClassicalFPP.SectionFiveQuaternionicCompactRepresentation

/-! The compact quaternionic action on the real L² space. -/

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

def endQuaternionLpCompactAction (u : unitary ℍ) : H →L[ℝ] H :=
  ((Unitary.mulLeft ℝ ℍ u).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
    2 (endSphereMeasure E)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (endQuaternionSphereRight u)
      (endQuaternionSphereRight_preserving u)).toContinuousLinearMap

theorem endQuaternionLpCompactAction_ae (u : unitary ℍ) (f : H) :
    endQuaternionLpCompactAction u f =ᵐ[endSphereMeasure E]
      fun z ↦ (u : ℍ) * f (endQuaternionSphereRight u z) := by
  let L := (Unitary.mulLeft ℝ ℍ u).toContinuousLinearEquiv.toContinuousLinearMap
  let g := Lp.compMeasurePreserving (endQuaternionSphereRight u)
    (endQuaternionSphereRight_preserving u) f
  have hv := L.coeFn_compLp g
  have hg := Lp.coeFn_compMeasurePreserving f (endQuaternionSphereRight_preserving u)
  filter_upwards [hv, hg] with z hz hgz
  change (L.compLp g) z = _
  rw [hz, hgz]
  rfl

theorem endQuaternionLpCompactAction_toLp [NeZero d] (u : unitary ℍ) (f : C(S, ℍ)) :
    endQuaternionLpCompactAction u (endQuaternionLp f) =
      endQuaternionLp (endQuaternionCompactAction u f) := by
  apply Lp.ext
  have hp := (endQuaternionSphereRight_preserving u).quasiMeasurePreserving.ae
    (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := endSphereMeasure E) f)
  filter_upwards [endQuaternionLpCompactAction_ae u (endQuaternionLp f), hp,
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := endSphereMeasure E)
      (endQuaternionCompactAction u f)] with z hl hf hr
  simp only [endQuaternionLp] at *
  rw [hl, hr, hf]
  rfl

theorem endQuaternionLpCompactAction_one :
    endQuaternionLpCompactAction (d := d) 1 = ContinuousLinearMap.id ℝ H := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [endQuaternionLpCompactAction_ae 1 f] with z hz
  simpa using hz

theorem endQuaternionLpCompactAction_mul (u v : unitary ℍ) :
    endQuaternionLpCompactAction (d := d) (u * v) =
      (endQuaternionLpCompactAction u).comp (endQuaternionLpCompactAction v) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hp := (endQuaternionSphereRight_preserving u).quasiMeasurePreserving.ae
    (endQuaternionLpCompactAction_ae v f)
  filter_upwards [endQuaternionLpCompactAction_ae (u * v) f,
    endQuaternionLpCompactAction_ae u (endQuaternionLpCompactAction v f), hp] with z h1 h2 h3
  change (endQuaternionLpCompactAction (u * v) f) z =
    (endQuaternionLpCompactAction u (endQuaternionLpCompactAction v f)) z
  rw [h1, h2, h3, endQuaternionSphereRight_mul]
  simp [mul_assoc]

def endQuaternionLpCompactRepresentation : Representation ℝ (unitary ℍ) H where
  toFun u := (endQuaternionLpCompactAction u).toLinearMap
  map_one' := congrArg ContinuousLinearMap.toLinearMap endQuaternionLpCompactAction_one
  map_mul' u v := congrArg ContinuousLinearMap.toLinearMap (endQuaternionLpCompactAction_mul u v)

theorem endQuaternionLpCompactAction_norm (u : unitary ℍ) (f : H) :
    ‖endQuaternionLpCompactAction u f‖ = ‖f‖ := by
  calc
    ‖endQuaternionLpCompactAction u f‖ =
        ‖Lp.compMeasurePreserving (endQuaternionSphereRight u)
          (endQuaternionSphereRight_preserving u) f‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      apply congrArg ENNReal.toReal
      apply eLpNorm_congr_norm_ae
      filter_upwards [endQuaternionLpCompactAction_ae u f,
        Lp.coeFn_compMeasurePreserving f (endQuaternionSphereRight_preserving u)] with z h1 h2
      rw [h1, h2]
      exact CStarRing.norm_coe_unitary_mul u _
    _ = ‖f‖ := Lp.norm_compMeasurePreserving f (endQuaternionSphereRight_preserving u)

theorem endQuaternionLpCompactAction_coefficient [NeZero d] (u : unitary ℍ) (i : Fin d) (w : ℍ) :
    endQuaternionLpCompactAction u (endQuaternionCoefficient true i w) =
      endQuaternionCoefficient true i w := by
  simp only [endQuaternionCoefficient_apply, ↓reduceIte]
  rw [endQuaternionLpCompactAction_toLp, endQuaternionCompactAction_conjugate]

theorem endQuaternionLpCompactAction_fixed [NeZero d] (u : unitary ℍ) (f : H)
    (hf : f ∈ endQuaternionType d) : endQuaternionLpCompactAction u f = f := by
  obtain ⟨v, rfl⟩ := hf
  simp only [endQuaternionInsertion_apply, map_sum, endQuaternionLpCompactAction_coefficient]

end ClassicalFPP.SectionFive
