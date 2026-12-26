import ClassicalFPP.SectionFiveQuaternionicBoost

/-! The spherical compact picture from the norm of the weight-one cocycle. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

theorem quaternionicWeightOneMultiplier_norm (x : ℝ) (d : ℕ) (q w : ℍ) (hq : q ≠ 0) :
    ‖quaternionicWeightOneMultiplier x d q w‖ =
      Quaternion.normSq q ^ (-x - (d : ℝ) - 1 / 2) * ‖w‖ := by
  rw [quaternionicWeightOneMultiplier, norm_smul, norm_mul, norm_inv,
    Real.norm_of_nonneg (Real.rpow_nonneg Quaternion.normSq_nonneg (-x - (d : ℝ))),
    quaternionicNormSq_rpow, quaternionicNormSq_rpow, ← mul_assoc,
    ← Real.rpow_neg_one ‖q‖, ← Real.rpow_add (norm_pos_iff.mpr hq)]
  congr 1
  congr 1
  ring

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "S" => sphere (0 : E) 1
local notation "G" => endQuaternionRankOneGroup d

def endQuaternionSphericalWeight (x : ℝ) (g : G) : C(S, ℂ) :=
  ⟨fun ζ ↦ (‖endQuaternionInducingWeight x g ζ‖ : ℂ),
    Complex.continuous_ofReal.comp (continuous_norm.comp (endQuaternionInducingWeight x g).continuous)⟩

@[simp] theorem endQuaternionSphericalWeight_apply (x : ℝ) (g : G) (ζ : S) :
    endQuaternionSphericalWeight x g ζ = (‖endQuaternionInducingWeight x g ζ‖ : ℂ) := rfl

theorem endQuaternionSphericalWeight_formula (x : ℝ) (g : G) (ζ : S) :
    endQuaternionSphericalWeight x g ζ =
      ((Quaternion.normSq (endQuaternionDenominator g ζ) ^ (-x - (d : ℝ) - 1 / 2) : ℝ) : ℂ) := by
  apply congrArg Complex.ofReal
  simpa only [endQuaternionInducingWeight_apply, quaternionicWeightOneMultiplier, mul_one, norm_one]
    using quaternionicWeightOneMultiplier_norm x d (endQuaternionDenominator g ζ) 1
      (endQuaternionDenominator_ne_zero g ζ)

@[simp] theorem endQuaternionSphericalWeight_one (x : ℝ) :
    endQuaternionSphericalWeight (d := d) x 1 = 1 := by
  apply ContinuousMap.ext
  intro ζ
  simp

theorem endQuaternionSphericalWeight_mul (x : ℝ) (g h : G) (ζ : S) :
    endQuaternionSphericalWeight x (g * h) ζ = endQuaternionSphericalWeight x h ζ *
      endQuaternionSphericalWeight x g (endQuaternionBoundary h ζ) := by
  simp only [endQuaternionSphericalWeight_apply, endQuaternionInducingWeight_mul,
    norm_mul, Complex.ofReal_mul]

def endQuaternionSphericalAction (x : ℝ) (g : G) : C(S, ℂ) →ₗ[ℂ] C(S, ℂ) where
  toFun f := endQuaternionSphericalWeight x g⁻¹ * f.comp
    ⟨endQuaternionBoundary g⁻¹, endQuaternionBoundary_continuous g⁻¹⟩
  map_add' f h := by
    apply ContinuousMap.ext
    intro ζ
    simp [mul_add]
  map_smul' z f := by
    apply ContinuousMap.ext
    intro ζ
    simp [mul_smul_comm]

@[simp] theorem endQuaternionSphericalAction_apply (x : ℝ) (g : G) (f : C(S, ℂ)) (ζ : S) :
    endQuaternionSphericalAction x g f ζ =
      endQuaternionSphericalWeight x g⁻¹ ζ * f (endQuaternionBoundary g⁻¹ ζ) := rfl

def endQuaternionSphericalRepresentation (x : ℝ) : Representation ℂ G C(S, ℂ) where
  toFun := endQuaternionSphericalAction x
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
    change endQuaternionSphericalWeight x ((g * h)⁻¹) ζ *
      f (endQuaternionBoundary ((g * h)⁻¹) ζ) =
        endQuaternionSphericalWeight x g⁻¹ ζ * (endQuaternionSphericalWeight x h⁻¹
          (endQuaternionBoundary g⁻¹ ζ) *
            f (endQuaternionBoundary h⁻¹ (endQuaternionBoundary g⁻¹ ζ)))
    rw [mul_inv_rev, endQuaternionSphericalWeight_mul, endQuaternionBoundary_mul, mul_assoc]

def endQuaternionSphericalContinuous (x : ℝ) (g : G) : C(S, ℂ) →L[ℂ] C(S, ℂ) where
  toLinearMap := endQuaternionSphericalAction x g
  cont := continuous_const.mul (ContinuousMap.compCLM ℂ ℂ
    ⟨endQuaternionBoundary g⁻¹, endQuaternionBoundary_continuous g⁻¹⟩).continuous

theorem endQuaternionSphericalRepresentation_compact (x : ℝ) (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (f : C(S, ℂ)) (ζ : S) :
    endQuaternionSphericalRepresentation x (endQuaternionCompactEmbedding (A, u)) f ζ =
      f (endQuaternionSphereRight u (endQuaternionLargeSphere A ζ)) := by
  change (‖endQuaternionInducingWeight x (endQuaternionCompactEmbedding (A, u))⁻¹ ζ‖ : ℂ) *
    f (endQuaternionBoundary (endQuaternionCompactEmbedding (A, u))⁻¹ ζ) = _
  rw [endQuaternionBoundary_compact_inv,
    ← map_inv (endQuaternionCompactEmbedding (d := d)) (A, u)]
  change (‖endQuaternionInducingWeight x (endQuaternionCompactEmbedding (A⁻¹, u⁻¹)) ζ‖ : ℂ) * _ = _
  rw [endQuaternionInducingWeight_compact]
  have hu : ‖(u : ℍ)‖ = 1 := by simpa using (Unitary.mulLeft ℝ ℍ u).norm_map (1 : ℍ)
  simp [Unitary.coe_inv, hu]

end ClassicalFPP.SectionFive
