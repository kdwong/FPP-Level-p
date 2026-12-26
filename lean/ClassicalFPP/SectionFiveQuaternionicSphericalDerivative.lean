import ClassicalFPP.SectionFiveQuaternionicSpherical
import ClassicalFPP.SectionFiveQuaternionicBoostDerivative

/-! The spherical first variation along the actual hyperbolic subgroup. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

def endQuaternionRealPart : ℍ →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ (1 : ℍ))

@[simp] theorem endQuaternionRealPart_apply (q : ℍ) : endQuaternionRealPart q = (q.re : ℂ) := by
  simp [endQuaternionRealPart, Quaternion.inner_def, Quaternion.re_mul]

@[simp] theorem endQuaternionRealPart_star (q : ℍ) :
    endQuaternionRealPart (star q) = endQuaternionRealPart q := by simp

theorem endQuaternionComplexNorm_hasFDerivAt_one :
    HasFDerivAt (fun q : ℍ ↦ (‖q‖ : ℂ)) endQuaternionRealPart 1 := by
  have hn : HasFDerivAt (fun q : ℍ ↦ ‖q‖) (innerSL ℝ (1 : ℍ)) 1 := by
    have h := (hasStrictFDerivAt_norm_sq (1 : ℍ)).hasFDerivAt.sqrt (by norm_num)
    convert! h using 1
    · funext q
      simp
    · ext q
      simp
  exact Complex.ofRealCLM.hasFDerivAt.comp 1 hn

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "S" => sphere (0 : E) 1

def endQuaternionSphericalCoordinate (i : Fin d) : C(S, ℂ) :=
  (ContinuousLinearMap.compLeftContinuous ℝ S endQuaternionRealPart) (endQuaternionContinuous i)

@[simp] theorem endQuaternionSphericalCoordinate_apply (i : Fin d) (ζ : S) :
    endQuaternionSphericalCoordinate i ζ = ((endQuaternion (ζ : E) i).re : ℂ) :=
  endQuaternionRealPart_apply _

variable (m : ℕ)
local notation "E₁" => EuclideanSpace ℝ (Fin (m + 1) × Fin 4)
local notation "S₁" => sphere (0 : E₁) 1

theorem endQuaternionSpherical_constant_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t ↦ endQuaternionSphericalRepresentation x (endQuaternionBoost m t)
      (ContinuousMap.const S₁ 1))
      ((2 * x + 2 * m + 3) • endQuaternionSphericalCoordinate 0) 0 := by
  have h0 : endQuaternionInducedRepresentation x (endQuaternionBoost m 0)
      (ContinuousMap.const S₁ (1 : ℍ)) = ContinuousMap.const S₁ 1 := by simp
  have h := continuousMap_comp_constant_hasDerivAt endQuaternionComplexNorm_hasFDerivAt_one
    (g := fun t ↦ endQuaternionSphericalRepresentation x (endQuaternionBoost m t) (ContinuousMap.const S₁ 1))
    (endQuaternionBoost_constant_hasDerivAt m x 1) h0 (fun t ζ ↦ by
      change endQuaternionSphericalWeight x (endQuaternionBoost m t)⁻¹ ζ * 1 =
        (‖endQuaternionInducingWeight x (endQuaternionBoost m t)⁻¹ ζ * 1‖ : ℂ)
      simp)
  have he : (ContinuousLinearMap.compLeftContinuous ℝ S₁ endQuaternionRealPart)
      (endQuaternionEndVariation x (EuclideanSpace.single (0, 0) 1 : E₁) 1) =
        (2 * x + 2 * m + 3) • endQuaternionSphericalCoordinate 0 := by
    apply ContinuousMap.ext
    intro ζ
    change endQuaternionRealPart (endQuaternionEndVariation x
      (EuclideanSpace.single (0, 0) 1 : E₁) 1 ζ) =
        (2 * x + 2 * m + 3) • endQuaternionRealPart (endQuaternion (ζ : E₁) 0)
    simp only [endQuaternionEndVariation, endQuaternionRealCoefficient_axis, star_star,
      ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.star_apply, ContinuousMap.const_apply, endQuaternionContinuous,
      ContinuousMap.coe_mk, mul_one]
    rw [map_add, map_smul, map_smul, endQuaternionRealPart_star]
    simp only [Nat.cast_add, Nat.cast_one]
    module
  simpa only [he] using! h

end ClassicalFPP.SectionFive
