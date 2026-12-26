import ClassicalFPP.SectionFiveQuaternionicInducedCompact

/-! The coefficient representation before passage to the Hilbert completion. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "S" => sphere (0 : E) 1
local notation "W" => PiLp 2 (fun _ : Fin d ↦ ℍ)
local notation "K" => endQuaternionUnitaryGroup d × unitary ℍ

theorem endQuaternionComplexCoefficient_injective :
    Function.Injective (endQuaternionComplexCoefficient (d := d)) := by
  intro v w h
  apply endQuaternionComplexInsertion_injective
  change endQuaternionLp (endQuaternionComplexCoefficient v) =
    endQuaternionLp (endQuaternionComplexCoefficient w)
  exact congrArg endQuaternionLp h

theorem endQuaternionComplexCoefficient_covariant (x : ℝ) (g : K) (v : W) :
    endQuaternionInducedRepresentation x (endQuaternionCompactEmbedding g)
      (endQuaternionComplexCoefficient v) =
        endQuaternionComplexCoefficient (endQuaternionComplexDefiningRepresentation g v) := by
  obtain ⟨A, u⟩ := g
  apply ContinuousMap.toLp_injective (𝕜 := ℝ) (p := 2) (μ := endSphereMeasure E)
  change endQuaternionLp (endQuaternionInducedRepresentation x (endQuaternionCompactEmbedding (A, u))
    (endQuaternionComplexCoefficient v)) = _
  rw [endQuaternionInducedRepresentation_compact_toLp]
  change endQuaternionComplexProductRepresentation (A, u) (endQuaternionComplexInsertion v) =
    endQuaternionComplexInsertion (endQuaternionComplexDefiningRepresentation (A, u) v)
  exact endQuaternionComplexInsertion_covariant (A, u) v

theorem endQuaternionComplexCoefficient_single (i : Fin d) (w : ℍ) :
    endQuaternionComplexCoefficient (PiLp.single 2 i w : W) =
      star (endQuaternionContinuous i) * ContinuousMap.const S w := by
  apply ContinuousMap.ext
  intro ζ
  simp [endQuaternionComplexCoefficient, PiLp.single_apply, mul_ite]

theorem endQuaternionLargeAction_permutation_column (e : Equiv.Perm (Fin d)) (i : Fin d) (w : ℍ) :
    endQuaternionLargeAction (endQuaternionPermutation e)
      (star (endQuaternionContinuous i) * ContinuousMap.const S w) =
        star (endQuaternionContinuous (e i)) * ContinuousMap.const S w := by
  have h := endQuaternionComplexCoefficient_covariant 0 (endQuaternionPermutation e, 1)
    (PiLp.single 2 i w)
  rw [endQuaternionPermutation_single] at h
  simpa only [endQuaternionInducedRepresentation_compact, endQuaternionCompactAction_one,
    LinearMap.id_apply, endQuaternionComplexCoefficient_single] using! h

end ClassicalFPP.SectionFive
