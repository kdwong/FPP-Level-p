import ClassicalFPP.SectionFiveQuaternionicComplexType

/-! Comparison of the real and complex coefficient projections. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "H" => Lp ℍ 2 (endSphereMeasure E)
local notation "T" => (Subrepresentation.toSubmodule (endQuaternionComplexType (d := d)))

omit [NeZero d] in
theorem endQuaternionLp_real_inner (f h : H) :
    ⟪f, h⟫_ℝ = (⟪f, h⟫_ℂ).re := by
  change ⟪f, h⟫_ℝ = RCLike.re (⟪f, h⟫_ℂ)
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]

theorem endQuaternionComplexProjection_real (f : H) :
    (T).starProjection f = (endQuaternionType d).starProjection f := by
  have hm {w : H} (hw : w ∈ T) : w ∈ endQuaternionType d := by
    rwa [← endQuaternionComplexType_restrict]
  apply (T).eq_starProjection_of_mem_of_inner_eq_zero
  · change (endQuaternionType d).starProjection f ∈ (T).restrictScalars ℝ
    rw [endQuaternionComplexType_restrict]
    exact Submodule.starProjection_apply_mem _ _
  · have hr (w : H) (hw : w ∈ T) :
        (⟪f - (endQuaternionType d).starProjection f, w⟫_ℂ).re = 0 := by
      rw [← endQuaternionLp_real_inner]
      exact Submodule.starProjection_inner_eq_zero _ _ (hm hw)
    intro w hw
    apply Complex.ext
    · simpa using hr w hw
    · have hi := hr (Complex.I • w) ((T).smul_mem Complex.I hw)
      simpa only [inner_smul_right, Complex.I_mul_re, neg_eq_zero, Complex.zero_im] using hi

theorem endQuaternionComplex_projection (i : Fin d) (w : ℍ) :
    (T).starProjection (endQuaternionCoefficient false i w) =
      -((1 / 2 : ℝ) • endQuaternionCoefficient true i w) := by
  rw [endQuaternionComplexProjection_real, endQuaternion_projection]

theorem endQuaternionComplex_projection_conjugate (i : Fin d) (w : ℍ) :
    (T).starProjection (endQuaternionCoefficient true i w) =
      endQuaternionCoefficient true i w := by
  rw [endQuaternionComplexProjection_real, endQuaternion_projection_conjugate]

theorem endQuaternionComplex_projected_multiplier (x : ℝ) (i : Fin d) (w : ℍ) :
    (T).starProjection (((x + d + 1) • endQuaternionCoefficient false i w) +
      (x + d) • endQuaternionCoefficient true i w) =
      ((x + d - 1) / 2) • endQuaternionCoefficient true i w := by
  rw [endQuaternionComplexProjection_real, endQuaternion_projected_multiplier]

theorem endQuaternionComplex_projected_multiplier_ne_zero {x : ℝ} (hx : 0 < x)
    (i : Fin d) {w : ℍ} (hw : w ≠ 0) :
    (T).starProjection (((x + d + 1) • endQuaternionCoefficient false i w) +
      (x + d) • endQuaternionCoefficient true i w) ≠ 0 := by
  rw [endQuaternionComplexProjection_real]
  exact endQuaternion_projected_multiplier_ne_zero x hx i w hw

theorem endQuaternionComplexProjection_covariant
    (g : endQuaternionUnitaryGroup d × unitary ℍ) (f : H) :
    (T).starProjection (endQuaternionComplexProductRepresentation g f) =
      endQuaternionComplexProductRepresentation g ((T).starProjection f) := by
  have ht : (T).map (endQuaternionComplexProductIsometry g).toLinearMap = T := by
    apply le_antisymm
    · rintro _ ⟨h, hh, rfl⟩
      exact endQuaternionComplexType.apply_mem_toSubmodule g hh
    · intro h hh
      refine ⟨endQuaternionComplexProductRepresentation g⁻¹ h,
        endQuaternionComplexType.apply_mem_toSubmodule g⁻¹ hh, ?_⟩
      exact (endQuaternionComplexProductRepresentation (d := d)).self_inv_apply g h
  have hc := (endQuaternionComplexProductIsometry g).map_starProjection T f
  simpa only [ht] using! hc.symm

end ClassicalFPP.SectionFive
