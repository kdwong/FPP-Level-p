import ClassicalFPP.SectionFiveQuaternionicBoundary
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The quaternionic weight-one action in the continuous compact picture. -/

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

def endQuaternionInducingWeight (x : ℝ) (g : G) : C(S, ℍ) :=
  ⟨fun ζ ↦ Quaternion.normSq (endQuaternionDenominator g ζ) ^ (-x - (d : ℝ)) •
    (endQuaternionDenominator g ζ)⁻¹,
    ((Quaternion.continuous_normSq.comp (endQuaternionDenominator_continuous g)).rpow_const
      (fun ζ ↦ Or.inl (Quaternion.normSq_ne_zero.mpr (endQuaternionDenominator_ne_zero g ζ)))).smul
      ((endQuaternionDenominator_continuous g).inv₀ (endQuaternionDenominator_ne_zero g))⟩

@[simp] theorem endQuaternionInducingWeight_apply (x : ℝ) (g : G) (ζ : S) :
    endQuaternionInducingWeight x g ζ = Quaternion.normSq (endQuaternionDenominator g ζ) ^
      (-x - (d : ℝ)) • (endQuaternionDenominator g ζ)⁻¹ := rfl

@[simp] theorem endQuaternionInducingWeight_one (x : ℝ) :
    endQuaternionInducingWeight (d := d) x 1 = 1 := by
  apply ContinuousMap.ext
  intro ζ
  simp

theorem endQuaternionInducingWeight_mul (x : ℝ) (g h : G) (ζ : S) :
    endQuaternionInducingWeight x (g * h) ζ = endQuaternionInducingWeight x h ζ *
      endQuaternionInducingWeight x g (endQuaternionBoundary h ζ) := by
  simp only [endQuaternionInducingWeight_apply, endQuaternionDenominator_mul, map_mul,
    Real.mul_rpow Quaternion.normSq_nonneg Quaternion.normSq_nonneg, mul_inv_rev,
    smul_mul_assoc, mul_smul_comm, smul_smul]

def endQuaternionInducedAction (x : ℝ) (g : G) : C(S, ℍ) →ₗ[ℂ] C(S, ℍ) where
  toFun f := endQuaternionInducingWeight x g⁻¹ * f.comp
    ⟨endQuaternionBoundary g⁻¹, endQuaternionBoundary_continuous g⁻¹⟩
  map_add' f h := by
    apply ContinuousMap.ext
    intro ζ
    simp [mul_add]
  map_smul' z f := by
    apply ContinuousMap.ext
    intro ζ
    simp [mul_smul_comm]

@[simp] theorem endQuaternionInducedAction_apply (x : ℝ) (g : G) (f : C(S, ℍ)) (ζ : S) :
    endQuaternionInducedAction x g f ζ =
      endQuaternionInducingWeight x g⁻¹ ζ * f (endQuaternionBoundary g⁻¹ ζ) := rfl

def endQuaternionInducedRepresentation (x : ℝ) : Representation ℂ G C(S, ℍ) where
  toFun := endQuaternionInducedAction x
  map_one' := by
    apply LinearMap.ext
    intro f
    apply ContinuousMap.ext
    intro ζ
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply ContinuousMap.ext
    intro ζ
    change endQuaternionInducingWeight x ((g * h)⁻¹) ζ *
      f (endQuaternionBoundary ((g * h)⁻¹) ζ) =
        endQuaternionInducingWeight x g⁻¹ ζ * (endQuaternionInducingWeight x h⁻¹
          (endQuaternionBoundary g⁻¹ ζ) *
            f (endQuaternionBoundary h⁻¹ (endQuaternionBoundary g⁻¹ ζ)))
    rw [mul_inv_rev, endQuaternionInducingWeight_mul, endQuaternionBoundary_mul, mul_assoc]

theorem endQuaternionInducedRepresentation_multiplier (x : ℝ) (g : G)
    (f : C(S, ℍ)) (ζ : S) :
    endQuaternionInducedRepresentation x g f ζ = quaternionicWeightOneMultiplier x d
      (endQuaternionDenominator g⁻¹ ζ) (f (endQuaternionBoundary g⁻¹ ζ)) := by
  change (Quaternion.normSq (endQuaternionDenominator g⁻¹ ζ) ^ (-x - (d : ℝ)) •
    (endQuaternionDenominator g⁻¹ ζ)⁻¹) * f (endQuaternionBoundary g⁻¹ ζ) =
      Quaternion.normSq (endQuaternionDenominator g⁻¹ ζ) ^ (-x - (d : ℝ)) •
        ((endQuaternionDenominator g⁻¹ ζ)⁻¹ * f (endQuaternionBoundary g⁻¹ ζ))
  exact smul_mul_assoc _ _ _

end ClassicalFPP.SectionFive
