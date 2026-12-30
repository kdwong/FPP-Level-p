import ClassicalFPP.SectionFiveQuaternionicBoostDerivative
import ClassicalFPP.SectionFiveQuaternionicContinuousType

/-! The weight-one scalar of every continuous normalized group intertwiner. -/

noncomputable section
open Metric
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace ClassicalFPP.SectionFive

variable (m : ℕ) (x : ℝ)
local notation "E" => EuclideanSpace ℝ (Fin (m + 1) × Fin 4)
local notation "S" => sphere (0 : E) 1
local notation "Qbar" => (star (endQuaternionContinuous (d := m + 1) 0))

variable (J : (endQuaternionInducedRepresentation (d := m + 1) x).IntertwiningMap
  (endQuaternionInducedRepresentation (-x)))

theorem endQuaternionIntertwiner_apply (g : endQuaternionRankOneGroup (m + 1)) (f : C(S, ℍ)) :
    J (endQuaternionInducedRepresentation x g f) = endQuaternionInducedRepresentation (-x) g (J f) :=
  congrArg (fun L : C(S, ℍ) →ₗ[ℂ] C(S, ℍ) ↦ L f) (J.isIntertwining' g)

theorem endQuaternionIntertwiner_compact (A : endQuaternionUnitaryGroup (m + 1)) (f : C(S, ℍ)) :
    J (endQuaternionLargeAction A f) = endQuaternionLargeAction A (J f) := by
  simpa only [endQuaternionInducedRepresentation_compact, endQuaternionCompactAction_one,
    LinearMap.id_apply] using! endQuaternionIntertwiner_apply m x J (endQuaternionCompactEmbedding (A, 1)) f

theorem endQuaternionIntertwiner_variation (hJ : Continuous J)
    (h0 : ∀ w, J (ContinuousMap.const S w) = ContinuousMap.const S w) (w : ℍ) :
    J (endQuaternionEndVariation x (EuclideanSpace.single (0, 0) 1 : E) w) =
      endQuaternionEndVariation (-x) (EuclideanSpace.single (0, 0) 1 : E) w := by
  let L : C(S, ℍ) →L[ℝ] C(S, ℍ) :=
    { toLinearMap := J.toLinearMap.restrictScalars ℝ, cont := hJ }
  have h := L.hasFDerivAt.comp_hasDerivAt 0 (endQuaternionBoost_constant_hasDerivAt m x w)
  change HasDerivAt (fun t ↦ J (endQuaternionInducedRepresentation x (endQuaternionBoost m t)
    (ContinuousMap.const S w)))
    (J (endQuaternionEndVariation x (EuclideanSpace.single (0, 0) 1 : E) w)) 0 at h
  have he : HasDerivAt (fun t ↦ endQuaternionInducedRepresentation (-x) (endQuaternionBoost m t)
      (ContinuousMap.const S w))
      (J (endQuaternionEndVariation x (EuclideanSpace.single (0, 0) 1 : E) w)) 0 := by
    simpa only [endQuaternionIntertwiner_apply, h0] using! h
  exact he.unique (endQuaternionBoost_constant_hasDerivAt m (-x) w)

theorem endQuaternionIntertwiner_axis_relation (hJ : Continuous J)
    (h0 : ∀ w, J (ContinuousMap.const S w) = ContinuousMap.const S w) (w : ℍ) :
    (2 * (x + m)) • J (Qbar * ContinuousMap.const S w) =
      (2 * (m - x)) • (Qbar * ContinuousMap.const S w) := by
  have h := congrArg J (endQuaternionEndVariation_average x (0 : Fin (m + 1)) w)
  have hs (r : ℝ) (f : C(S, ℍ)) : J (r • f) = r • J f :=
    J.toLinearMap.map_smul_of_tower r f
  simp only [map_sum, endQuaternionIntertwiner_compact,
    endQuaternionIntertwiner_variation m x J hJ h0, hs] at h
  rw [endQuaternionEndVariation_average] at h
  have hp : 2 * (x + (m + 1 : ℕ) - 1) = 2 * (x + m) := by push_cast; ring
  have hn : 2 * (-x + (m + 1 : ℕ) - 1) = 2 * (m - x) := by push_cast; ring
  simpa only [hp, hn] using h.symm

theorem endQuaternionIntertwiner_axis_scalar (hJ : Continuous J)
    (h0 : ∀ w, J (ContinuousMap.const S w) = ContinuousMap.const S w)
    (hx : x + m ≠ 0) (w : ℍ) :
    J (Qbar * ContinuousMap.const S w) = ((m - x) / (m + x)) • (Qbar * ContinuousMap.const S w) := by
  have h := endQuaternionIntertwiner_axis_relation m x J hJ h0 w
  have hc : 2 * (x + m) ≠ 0 := mul_ne_zero two_ne_zero hx
  have hx' : (m : ℝ) + x ≠ 0 := by simpa only [add_comm] using hx
  have hcoef : (2 * (x + m))⁻¹ * (2 * (m - x)) = (m - x) / (m + x) := by
    field_simp [hx, hx']
    ring
  calc
    _ = (2 * (x + m))⁻¹ • ((2 * (x + m)) • J (Qbar * ContinuousMap.const S w)) := by
      apply ContinuousMap.ext
      intro ζ
      change _ = (2 * (x + m))⁻¹ • ((2 * (x + m)) • J (Qbar * ContinuousMap.const S w) ζ)
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = (2 * (x + m))⁻¹ • ((2 * (m - x)) • (Qbar * ContinuousMap.const S w)) := by rw [h]
    _ = _ := by
      apply ContinuousMap.ext
      intro ζ
      let v := (Qbar * ContinuousMap.const S w) ζ
      change (2 * (x + m))⁻¹ • ((2 * (m - x)) • v) = ((m - x) / (m + x)) • v
      rw [smul_smul, hcoef]

theorem endQuaternionIntertwiner_column_scalar (hJ : Continuous J)
    (h0 : ∀ w, J (ContinuousMap.const S w) = ContinuousMap.const S w)
    (hx : x + m ≠ 0) (i : Fin (m + 1)) (w : ℍ) :
    J (star (endQuaternionContinuous i) * ContinuousMap.const S w) =
      ((m - x) / (m + x)) • (star (endQuaternionContinuous i) * ContinuousMap.const S w) := by
  let A := endQuaternionPermutation (Equiv.swap (0 : Fin (m + 1)) i)
  have hp : endQuaternionLargeAction A (Qbar * ContinuousMap.const S w) =
      star (endQuaternionContinuous i) * ContinuousMap.const S w := by
    simpa only [Equiv.swap_apply_left] using
      endQuaternionLargeAction_permutation_column (Equiv.swap (0 : Fin (m + 1)) i) 0 w
  calc
    _ = J (endQuaternionLargeAction A (Qbar * ContinuousMap.const S w)) := by rw [hp]
    _ = endQuaternionLargeAction A (J (Qbar * ContinuousMap.const S w)) :=
      endQuaternionIntertwiner_compact m x J A _
    _ = endQuaternionLargeAction A (((m - x) / (m + x)) • (Qbar * ContinuousMap.const S w)) := by
      rw [endQuaternionIntertwiner_axis_scalar m x J hJ h0 hx]
    _ = _ := by rw [map_smul, hp]

theorem endQuaternionIntertwiner_coefficient_scalar (hJ : Continuous J)
    (h0 : ∀ w, J (ContinuousMap.const S w) = ContinuousMap.const S w)
    (hx : x + m ≠ 0) (v : PiLp 2 (fun _ : Fin (m + 1) ↦ ℍ)) :
    J (endQuaternionComplexCoefficient v) = ((m - x) / (m + x)) • endQuaternionComplexCoefficient v := by
  change J (∑ i, star (endQuaternionContinuous i) * ContinuousMap.const S (v i)) =
    ((m - x) / (m + x)) • ∑ i, star (endQuaternionContinuous i) * ContinuousMap.const S (v i)
  rw [map_sum]
  calc
    _ = ∑ i, ((m - x) / (m + x)) •
        (star (endQuaternionContinuous i) * ContinuousMap.const S (v i)) :=
      Finset.sum_congr rfl (fun i _ ↦ endQuaternionIntertwiner_column_scalar m x J hJ h0 hx i (v i))
    _ = _ := by
      apply ContinuousMap.ext
      intro ζ
      simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, Finset.smul_sum]

theorem endQuaternionIntertwiner_coefficient_injective (hJ : Continuous J)
    (h0 : ∀ w, J (ContinuousMap.const S w) = ContinuousMap.const S w) (hx : (m : ℝ) < x) :
    Function.Injective (fun v : PiLp 2 (fun _ : Fin (m + 1) ↦ ℍ) ↦
      J (endQuaternionComplexCoefficient v)) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx0 : x + m ≠ 0 := by linarith
  have hc : ((m : ℝ) - x) / (m + x) ≠ 0 := div_ne_zero (by linarith) (by linarith)
  intro v w h
  change J (endQuaternionComplexCoefficient v) = J (endQuaternionComplexCoefficient w) at h
  rw [endQuaternionIntertwiner_coefficient_scalar m x J hJ h0 hx0,
    endQuaternionIntertwiner_coefficient_scalar m x J hJ h0 hx0] at h
  apply endQuaternionComplexCoefficient_injective
  apply ContinuousMap.ext
  intro ζ
  have hp := congrArg (fun f : C(S, ℍ) ↦ f ζ) h
  simp only [ContinuousMap.smul_apply] at hp
  have he := congrArg (fun q : ℍ ↦ (((m : ℝ) - x) / (m + x))⁻¹ • q) hp
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using he

end ClassicalFPP.SectionFive
