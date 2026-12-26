import ClassicalFPP.SectionFiveQuaternionicBoost
import ClassicalFPP.SectionFiveQuaternionicCurve
import ClassicalFPP.SectionFiveContinuousDerivative
import ClassicalFPP.SectionFiveQuaternionicAverage

/-! The actual weight-one group orbit and its projected Hilbert derivative. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable (m : ℕ)
local notation "E" => EuclideanSpace ℝ (Fin (m + 1) × Fin 4)
local notation "S" => sphere (0 : E) 1

def endQuaternionBoostDenominator (t : ℝ) : C(S, ℍ) :=
  (-Real.sinh t) • endQuaternionContinuous 0 + Real.cosh t • ContinuousMap.const S 1

@[simp] theorem endQuaternionBoostDenominator_apply (t : ℝ) (ζ : S) :
    endQuaternionBoostDenominator m t ζ =
      endQuaternionDenominator (endQuaternionBoost m t)⁻¹ ζ := by
  rw [← endQuaternionBoost_neg, endQuaternionDenominator_boost, Real.sinh_neg, Real.cosh_neg]
  rfl

@[simp] theorem endQuaternionBoostDenominator_zero :
    endQuaternionBoostDenominator m 0 = ContinuousMap.const S 1 := by
  apply ContinuousMap.ext
  intro ζ
  simp [endQuaternionBoostDenominator]

theorem endQuaternionBoostDenominator_hasDerivAt :
    HasDerivAt (endQuaternionBoostDenominator m) (-(endQuaternionContinuous 0)) 0 := by
  change HasDerivAt (fun t ↦ (-Real.sinh t) • endQuaternionContinuous 0 +
    Real.cosh t • ContinuousMap.const S 1) (-(endQuaternionContinuous 0)) 0
  have h :=
    ((Real.hasDerivAt_sinh 0).neg.smul_const (endQuaternionContinuous (d := m + 1) 0)).add
      ((Real.hasDerivAt_cosh 0).smul_const (ContinuousMap.const S (1 : ℍ)))
  convert! h using 1 <;> first | rfl | (apply ContinuousMap.ext; intro ζ; simp)

theorem endQuaternionBoost_constant_pointwise (x : ℝ) (w : ℍ) (ζ : S) :
    HasDerivAt (fun t ↦ endQuaternionInducedRepresentation x (endQuaternionBoost m t)
      (ContinuousMap.const S w) ζ)
      (endQuaternionEndVariation x (EuclideanSpace.single (0, 0) 1 : E) w ζ) 0 := by
  have hq : HasDerivAt (fun t ↦ endQuaternionDenominator (endQuaternionBoost m t)⁻¹ ζ)
      (-endQuaternion (ζ : E) 0) 0 := by
    simpa [endQuaternionContinuous] using!
      ((ContinuousMap.evalCLM ℝ ζ : C(S, ℍ) →L[ℝ] ℍ).hasFDerivAt).comp_hasDerivAt 0
        (endQuaternionBoostDenominator_hasDerivAt m)
  have h0 : endQuaternionDenominator (endQuaternionBoost m 0)⁻¹ ζ = 1 := by simp
  have h := quaternionicWeightOneMultiplier_curve x (m + 1) (endQuaternion (ζ : E) 0) w hq h0
  simpa [endQuaternionInducedRepresentation_multiplier, endQuaternionEndVariation,
    endQuaternionRealCoefficient_axis, endQuaternionContinuous] using! h

theorem endQuaternionBoost_constant_hasDerivAt (x : ℝ) (w : ℍ) :
    HasDerivAt (fun t ↦ endQuaternionInducedRepresentation x (endQuaternionBoost m t)
      (ContinuousMap.const S w))
      (endQuaternionEndVariation x (EuclideanSpace.single (0, 0) 1 : E) w) 0 := by
  let f : ℍ → ℍ := fun a ↦ quaternionicWeightOneMultiplier x (m + 1) a w
  have hf : DifferentiableAt ℝ f 1 :=
    quaternionicWeightOneMultiplier_differentiableAt_one x (m + 1) w
  have h := continuousMap_comp_constant_hasDerivAt hf.hasFDerivAt
    (g := fun t ↦ endQuaternionInducedRepresentation x (endQuaternionBoost m t) (ContinuousMap.const S w))
    (endQuaternionBoostDenominator_hasDerivAt m) (endQuaternionBoostDenominator_zero m)
    (fun t ζ ↦ by
      simp only [endQuaternionInducedRepresentation_multiplier, ContinuousMap.const_apply,
        endQuaternionBoostDenominator_apply]
      rfl)
  have he : (ContinuousLinearMap.compLeftContinuous ℝ S (fderiv ℝ f 1))
      (-(endQuaternionContinuous 0)) =
        endQuaternionEndVariation x (EuclideanSpace.single (0, 0) 1 : E) w := by
    apply ContinuousMap.ext
    intro ζ
    exact (((ContinuousMap.evalCLM ℝ ζ : C(S, ℍ) →L[ℝ] ℍ).hasFDerivAt).comp_hasDerivAt 0 h).unique
      (endQuaternionBoost_constant_pointwise m x w ζ)
  simpa only [he] using! h

theorem endQuaternionBoost_constant_Lp_hasDerivAt (x : ℝ) (w : ℍ) :
    HasDerivAt (fun t ↦ endQuaternionLp (endQuaternionInducedRepresentation x (endQuaternionBoost m t)
      (ContinuousMap.const S w)))
      (endQuaternionLp (endQuaternionEndVariation x (EuclideanSpace.single (0, 0) 1 : E) w)) 0 :=
  (endQuaternionLp (d := m + 1)).hasFDerivAt.comp_hasDerivAt 0
    (endQuaternionBoost_constant_hasDerivAt m x w)

theorem endQuaternionBoost_projected_hasDerivAt (x : ℝ) (w : ℍ) :
    HasDerivAt (fun t ↦ (endQuaternionComplexType (d := m + 1)).toSubmodule.starProjection
      (endQuaternionLp (endQuaternionInducedRepresentation x (endQuaternionBoost m t)
        (ContinuousMap.const S w))))
      (((x + (m + 1 : ℕ) - 1) / 2) • endQuaternionCoefficient true 0 w) 0 := by
  let P := (endQuaternionComplexType (d := m + 1)).toSubmodule.starProjection.restrictScalars ℝ
  have h := P.hasFDerivAt.comp_hasDerivAt 0 (endQuaternionBoost_constant_Lp_hasDerivAt m x w)
  simpa only [P, ContinuousLinearMap.coe_restrictScalars', Function.comp_apply, endQuaternionEndVariation_projection,
    endQuaternionEndTransition_single] using! h

end ClassicalFPP.SectionFive
