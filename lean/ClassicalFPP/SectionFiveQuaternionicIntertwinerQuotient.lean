import ClassicalFPP.SectionFiveQuaternionicIntertwiner
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The detecting coefficient representation survives the actual intertwiner kernel. -/

noncomputable section
open Metric
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable (m : ℕ) (x : ℝ)
local notation "E" => EuclideanSpace ℝ (Fin (m + 1) × Fin 4)
local notation "S" => sphere (0 : E) 1
local notation "W" => PiLp 2 (fun _ : Fin (m + 1) ↦ ℍ)
variable (J : (endQuaternionInducedRepresentation (d := m + 1) x).IntertwiningMap
  (endQuaternionInducedRepresentation (-x)))

theorem endQuaternionIntertwiner_kernel_stable (g : endQuaternionRankOneGroup (m + 1)) :
    J.toLinearMap.ker ≤ J.toLinearMap.ker.comap (endQuaternionInducedRepresentation x g) := by
  intro f hf
  change J (endQuaternionInducedRepresentation x g f) = 0
  rw [endQuaternionIntertwiner_apply, show J f = 0 from hf, map_zero]

def endQuaternionIntertwinerQuotient :
    Representation ℂ (endQuaternionRankOneGroup (m + 1)) (C(S, ℍ) ⧸ J.toLinearMap.ker) :=
  (endQuaternionInducedRepresentation x).quotient J.toLinearMap.ker
    (endQuaternionIntertwiner_kernel_stable m x J)

def endQuaternionCoefficientQuotient : W →ₗ[ℂ] (C(S, ℍ) ⧸ J.toLinearMap.ker) :=
  J.toLinearMap.ker.mkQ.comp endQuaternionComplexCoefficient

theorem endQuaternionCoefficientQuotient_covariant
    (k : endQuaternionUnitaryGroup (m + 1) × unitary ℍ) (v : W) :
    endQuaternionIntertwinerQuotient m x J (endQuaternionCompactEmbedding k)
      (endQuaternionCoefficientQuotient m x J v) =
        endQuaternionCoefficientQuotient m x J (endQuaternionComplexDefiningRepresentation k v) := by
  change J.toLinearMap.ker.mkQ (endQuaternionInducedRepresentation x
    (endQuaternionCompactEmbedding k) (endQuaternionComplexCoefficient v)) =
      J.toLinearMap.ker.mkQ (endQuaternionComplexCoefficient (endQuaternionComplexDefiningRepresentation k v))
  rw [endQuaternionComplexCoefficient_covariant]

theorem endQuaternionCoefficientQuotient_injective (hJ : Continuous J)
    (h0 : ∀ w, J (ContinuousMap.const S w) = ContinuousMap.const S w) (hx : (m : ℝ) < x) :
    Function.Injective (endQuaternionCoefficientQuotient m x J) := by
  intro v w h
  apply endQuaternionIntertwiner_coefficient_injective m x J hJ h0 hx
  let L := J.toLinearMap.ker.liftQ J.toLinearMap le_rfl
  simpa only [endQuaternionCoefficientQuotient, LinearMap.comp_apply,
    Submodule.liftQ_apply, Submodule.mkQ_apply] using! congrArg L h

end ClassicalFPP.SectionFive
