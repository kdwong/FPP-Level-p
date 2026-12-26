import ClassicalFPP.SectionFiveQuaternionicTransition

/-! The weight-one projected first variation in every quaternionic direction. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "S" => sphere (0 : E) 1
local notation "H" => Lp ℍ 2 (endSphereMeasure E)
local notation "T" => (Subrepresentation.toSubmodule (endQuaternionComplexType (d := d)))

omit [NeZero d] in
theorem endQuaternion_left_orthogonal_integral (i j : Fin d) (a v w : ℍ) :
    (∫ ζ : S, ⟪star (endQuaternion ζ i) * v,
      (a * endQuaternion ζ j + (1 / 2 : ℝ) • (star (endQuaternion ζ j) * star a)) * w⟫_ℝ
      ∂endSphereMeasure E) = 0 := by
  let c : ℍ →ₗ[ℝ] ℍ := (starLinearEquiv ℝ).toLinearMap
  let L : ℍ →ₗ[ℝ] ℍ := LinearMap.mul ℝ ℍ a +
    (1 / 2 : ℝ) • (((LinearMap.mul ℝ ℍ).flip (star a)).comp c)
  let B := (innerₗ ℍ).compl₁₂ (((LinearMap.mul ℝ ℍ).flip v).comp c)
    (((LinearMap.mul ℝ ℍ).flip w).comp L)
  have hs : ∑ r, B (endQuaternionBasis r) (endQuaternionBasis r) = 0 := by
    simp only [Fin.sum_univ_four]
    simp [B, L, c, endQuaternionBasis, Fin.ext_iff, Quaternion.inner_def,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    ring
  have h := endQuaternion_bilinear_moment i j B
  rw [hs] at h
  simpa [B, L, c, add_mul, smul_mul_assoc] using h

def endQuaternionLeftCoefficient (a : ℍ) (i : Fin d) (w : ℍ) : H :=
  endQuaternionLp ((ContinuousMap.const S a * endQuaternionContinuous i) * ContinuousMap.const S w)

theorem endQuaternionLeftCoefficient_orthogonal (i j : Fin d) (a v w : ℍ) :
    ⟪endQuaternionCoefficient true i v, endQuaternionLeftCoefficient a j w +
      (1 / 2 : ℝ) • endQuaternionCoefficient true j (star a * w)⟫_ℝ = 0 := by
  let g : C(S, ℍ) := ((ContinuousMap.const S a * endQuaternionContinuous j) +
    (1 / 2 : ℝ) • (star (endQuaternionContinuous j) * ContinuousMap.const S (star a))) *
      ContinuousMap.const S w
  have he : endQuaternionLeftCoefficient a j w +
      (1 / 2 : ℝ) • endQuaternionCoefficient true j (star a * w) = endQuaternionLp g := by
    simp only [endQuaternionLeftCoefficient, endQuaternionCoefficient_apply, ↓reduceIte]
    rw [← map_smul, ← map_add]
    congr 1
    apply ContinuousMap.ext
    intro ζ
    simp [g, add_mul, mul_assoc]
  rw [he]
  simp only [endQuaternionCoefficient_apply, ↓reduceIte, endQuaternionLp_inner]
  simpa [g, endQuaternionContinuous] using endQuaternion_left_orthogonal_integral i j a v w

theorem endQuaternion_left_projection (a : ℍ) (i : Fin d) (w : ℍ) :
    (endQuaternionType d).starProjection (endQuaternionLeftCoefficient a i w) =
      -((1 / 2 : ℝ) • endQuaternionCoefficient true i (star a * w)) := by
  apply (endQuaternionType d).eq_starProjection_of_mem_of_inner_eq_zero
    ((endQuaternionType d).neg_mem ((endQuaternionType d).smul_mem _
      (endQuaternionCoefficient_mem i (star a * w))))
  rintro y ⟨v, rfl⟩
  rw [sub_neg_eq_add, real_inner_comm, endQuaternionInsertion_apply, sum_inner]
  exact Finset.sum_eq_zero (fun j _ ↦ endQuaternionLeftCoefficient_orthogonal j i a (v j) w)

theorem endQuaternion_complex_left_projection (a : ℍ) (i : Fin d) (w : ℍ) :
    (T).starProjection (endQuaternionLeftCoefficient a i w) =
      -((1 / 2 : ℝ) • endQuaternionCoefficient true i (star a * w)) := by
  rw [endQuaternionComplexProjection_real, endQuaternion_left_projection]

theorem endQuaternionEndTransition_sum (z : E) (w : ℍ) :
    endQuaternionEndTransition z w = ∑ i, endQuaternionCoefficient true i (endQuaternion z i * w) := by
  rw [endQuaternionEndTransition_formula, endQuaternionRealCoefficient_toLp,
    endQuaternionInsertion_apply]
  simp only [endQuaternionScalarRight_apply]

theorem endQuaternionEndTransition_product (z : E) (w : ℍ) :
    endQuaternionLp (endQuaternionRealCoefficient z * ContinuousMap.const S w) =
      endQuaternionEndTransition z w := by
  rw [endQuaternionEndTransition_formula]
  congr 1
  apply ContinuousMap.ext
  intro ζ
  simp [endQuaternionRealCoefficient, endQuaternionScalarRight_apply, Finset.sum_mul, mul_assoc]

theorem endQuaternion_star_coefficient_projection (z : E) (w : ℍ) :
    (T).starProjection (endQuaternionLp (star (endQuaternionRealCoefficient z) *
      ContinuousMap.const S w)) = -((1 / 2 : ℝ) • endQuaternionEndTransition z w) := by
  have hq : endQuaternionLp (star (endQuaternionRealCoefficient z) * ContinuousMap.const S w) =
      ∑ i, endQuaternionLeftCoefficient (star (endQuaternion z i)) i w := by
    simp only [endQuaternionLeftCoefficient]
    rw [← map_sum]
    congr 1
    apply ContinuousMap.ext
    intro ζ
    simp [endQuaternionRealCoefficient, star_sum, star_mul, Finset.sum_mul, mul_assoc]
  rw [hq, map_sum, endQuaternionEndTransition_sum]
  simp only [endQuaternion_complex_left_projection, star_star, Finset.smul_sum,
    Finset.sum_neg_distrib]

def endQuaternionEndVariation (x : ℝ) (z : E) (w : ℍ) : C(S, ℍ) :=
  (((x + d + 1) • star (endQuaternionRealCoefficient z)) +
    (x + d) • endQuaternionRealCoefficient z) * ContinuousMap.const S w

theorem endQuaternionEndVariation_projection (x : ℝ) (z : E) (w : ℍ) :
    (T).starProjection (endQuaternionLp (endQuaternionEndVariation x z w)) =
      ((x + d - 1) / 2) • endQuaternionEndTransition z w := by
  have hv : endQuaternionLp (endQuaternionEndVariation x z w) =
      (x + d + 1) • endQuaternionLp (star (endQuaternionRealCoefficient z) * ContinuousMap.const S w) +
        (x + d) • endQuaternionEndTransition z w := by
    simp [endQuaternionEndVariation, add_mul, endQuaternionEndTransition_product]
  rw [hv, map_add, ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower, endQuaternion_star_coefficient_projection,
    Submodule.starProjection_eq_self_iff.mpr (endQuaternionEndTransition_mem z w)]
  module

theorem endQuaternionEndVariation_projection_ne_zero {x : ℝ} (hx : 0 < x)
    {z : E} (hz : z ≠ 0) {w : ℍ} (hw : w ≠ 0) :
    (T).starProjection (endQuaternionLp (endQuaternionEndVariation x z w)) ≠ 0 := by
  rw [endQuaternionEndVariation_projection]
  apply smul_ne_zero _ (endQuaternionEndTransition_ne_zero hz hw)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  exact ne_of_gt (by linarith : (0 : ℝ) < (x + d - 1) / 2)

omit [NeZero d] in
@[simp] theorem endQuaternionHermitian_star (z v : E) :
    star (endQuaternionHermitian z v) = endQuaternionHermitian v z := by
  simp [endQuaternionHermitian, star_sum, star_mul]

theorem endQuaternionEndVariation_hasDerivAt (x : ℝ) (z : E) (w : ℍ) (ζ : S) :
    HasDerivAt (fun t ↦ quaternionicWeightOneMultiplier x d
      (quaternionicEndLine (endQuaternionHermitian z ζ) t) w)
      (endQuaternionEndVariation x z w ζ) 0 := by
  simpa [endQuaternionEndVariation, endQuaternionRealCoefficient_apply] using!
    quaternionicWeightOneMultiplier_hasDerivAt x d (endQuaternionHermitian z ζ) w

end ClassicalFPP.SectionFive
