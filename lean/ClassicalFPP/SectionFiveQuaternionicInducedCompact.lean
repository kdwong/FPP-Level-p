import ClassicalFPP.SectionFiveQuaternionicInduced

/-! Continuity and the compact restriction of the quaternionic spherical action. -/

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
local notation "G" => endQuaternionRankOneGroup d

def endQuaternionInducedContinuous (x : ℝ) (g : G) : C(S, ℍ) →L[ℂ] C(S, ℍ) where
  toLinearMap := endQuaternionInducedAction x g
  cont := continuous_const.mul (ContinuousMap.compCLM ℂ ℍ
    ⟨endQuaternionBoundary g⁻¹, endQuaternionBoundary_continuous g⁻¹⟩).continuous

def endQuaternionInducedEquiv (x : ℝ) (g : G) : C(S, ℍ) ≃L[ℂ] C(S, ℍ) where
  toLinearEquiv :=
    { toLinearMap := endQuaternionInducedAction x g
      invFun := endQuaternionInducedAction x g⁻¹
      left_inv := (endQuaternionInducedRepresentation x).inv_self_apply g
      right_inv := (endQuaternionInducedRepresentation x).self_inv_apply g }
  continuous_toFun := (endQuaternionInducedContinuous x g).continuous
  continuous_invFun := (endQuaternionInducedContinuous x g⁻¹).continuous

theorem endQuaternionUnitary_normSq (u : unitary ℍ) : Quaternion.normSq (u : ℍ) = 1 := by
  have h : ((Quaternion.normSq (u : ℍ) : ℝ) : ℍ) = 1 := by
    rw [← Quaternion.star_mul_self]
    exact Unitary.coe_star_mul_self u
  simpa using congrArg QuaternionAlgebra.re h

theorem endQuaternionInducingWeight_compact (x : ℝ) (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (ζ : S) :
    endQuaternionInducingWeight x (endQuaternionCompactEmbedding (A, u)) ζ = (u : ℍ)⁻¹ := by
  simp only [endQuaternionInducingWeight_apply, endQuaternionDenominator_compact,
    endQuaternionUnitary_normSq, Real.one_rpow, one_smul]

theorem endQuaternionBoundary_compact_inv (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (ζ : S) :
    endQuaternionBoundary (endQuaternionCompactEmbedding (A, u))⁻¹ ζ =
      endQuaternionSphereRight u (endQuaternionLargeSphere A ζ) := by
  rw [← map_inv (endQuaternionCompactEmbedding (d := d)) (A, u)]
  apply Subtype.ext
  apply endQuaternionTuple.injective
  apply PiLp.ext
  intro i
  simp [endQuaternionBoundary, endQuaternionBoundaryValue, Unitary.coe_inv]

theorem endQuaternionInducedRepresentation_compact (x : ℝ) (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (f : C(S, ℍ)) :
    endQuaternionInducedRepresentation x (endQuaternionCompactEmbedding (A, u)) f =
      endQuaternionLargeAction A (endQuaternionCompactAction u f) := by
  apply ContinuousMap.ext
  intro ζ
  change endQuaternionInducingWeight x (endQuaternionCompactEmbedding (A, u))⁻¹ ζ *
    f (endQuaternionBoundary (endQuaternionCompactEmbedding (A, u))⁻¹ ζ) = _
  rw [endQuaternionBoundary_compact_inv,
    ← map_inv (endQuaternionCompactEmbedding (d := d)) (A, u)]
  change endQuaternionInducingWeight x (endQuaternionCompactEmbedding (A⁻¹, u⁻¹)) ζ * _ = _
  rw [endQuaternionInducingWeight_compact]
  simp [Unitary.coe_inv]

theorem endQuaternionInducedRepresentation_compact_toLp [NeZero d]
    (x : ℝ) (A : endQuaternionUnitaryGroup d) (u : unitary ℍ) (f : C(S, ℍ)) :
    endQuaternionLp (endQuaternionInducedRepresentation x (endQuaternionCompactEmbedding (A, u)) f) =
      endQuaternionComplexProductRepresentation (A, u) (endQuaternionLp f) := by
  change _ = endQuaternionProductRepresentation (A, u) (endQuaternionLp f)
  rw [endQuaternionInducedRepresentation_compact, endQuaternionProductRepresentation_toLp]

end ClassicalFPP.SectionFive
