import ClassicalFPP.SplitSymplecticEndRankOneCompactIntegral
import ClassicalFPP.SplitSymplecticEndRankOneWeightTwoTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneFourierScalars

/-!
# The first nontrivial scalar of the original rank-one compact integral
-/

noncomputable section
open ClassicalFPP.SplitSymplecticEnd ClassicalFPP.SectionThree
open Langlands.RealCoveringGroups Representation MeasureTheory
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem rankOneOriginal_weightTwo_sineMoment
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))]
    (s : ℝ) (hs : 0 < s) :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    ∀ f2 : (rankOneOriginalPrincipalSeries (s : ℂ)).toSubmodule,
      (∀ t : ℝ, f2.val.val (rankOneSymplecticRotation t :
        Matrix.symplecticGroup (Fin 1) ℝ) = rotationMode 2 (1 : ℂ) t) →
      (centeredSineKernelMoment s 0)⁻¹ •
        (∫ t in (0 : ℝ)..Real.pi,
          ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
            f2.val.val (rankOneSymplecticRotation t :
              Matrix.symplecticGroup (Fin 1) ℝ)) =
        (1 - (s : ℂ)) / (1 + (s : ℂ)) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  intro f2 hf2
  have hInt :
      (∫ t in (0 : ℝ)..Real.pi,
          ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
            f2.val.val (rankOneSymplecticRotation t :
              Matrix.symplecticGroup (Fin 1) ℝ)) =
        realSineKernelFourierMoment s 2 := by
    unfold realSineKernelFourierMoment
    apply intervalIntegral.integral_congr
    intro t _
    change ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
      f2.val.val (rankOneSymplecticRotation t :
        Matrix.symplecticGroup (Fin 1) ℝ) =
      ((Real.sin t ^ (s - 1) : ℝ) : ℂ) *
        Complex.exp ((((2 : ℝ) * t : ℝ) : ℂ) * Complex.I)
    rw [hf2 t]
    simp [rotationMode, smul_eq_mul]
  have hM : centeredSineKernelMoment s 0 =
      realSineKernelFourierMoment s 0 := by
    simpa using centeredSineKernelMoment_eq s 0
  have hScalar : realSineKernelFourierMoment s 2 /
      realSineKernelFourierMoment s 0 =
        (1 - (s : ℂ)) / (1 + (s : ℂ)) := by
    apply (div_eq_iff (realSineKernelFourierMoment_ne_zero hs (k := 0) (by norm_num))).mpr
    simpa [rankOneScalarProduct] using
      realSineKernelFourierMoment_outward hs (k := 0) (by norm_num) 1
  rw [hInt, hM]
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hScalar

/-- For every positive real parameter, the actual weight-two section has
the normalized sine moment prescribed by the first rank-one scalar. -/
theorem exists_rankOneOriginal_weightTwo_sineMoment
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))]
    (s : ℝ) (hs : 0 < s) :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    ∃ f2 : (rankOneOriginalPrincipalSeries (s : ℂ)).toSubmodule,
      (∀ t : ℝ, f2.val.val (rankOneSymplecticRotation t :
        Matrix.symplecticGroup (Fin 1) ℝ) = rotationMode 2 (1 : ℂ) t) ∧
      (centeredSineKernelMoment s 0)⁻¹ •
        (∫ t in (0 : ℝ)..Real.pi,
          ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
            f2.val.val (rankOneSymplecticRotation t :
              Matrix.symplecticGroup (Fin 1) ℝ)) =
        (1 - (s : ℂ)) / (1 + (s : ℂ)) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  obtain ⟨f2, hf2⟩ := exists_rankOneOriginal_weightTwo_vector n (s : ℂ)
  exact ⟨f2, hf2, rankOneOriginal_weightTwo_sineMoment n s hs f2 hf2⟩

/-- The normalized compact integral on the actual rank-one symplectic
principal series has scalar `(1-s)/(1+s)` on a normalized weight-two
section at the identity. -/
theorem exists_rankOneOriginal_compactIntegral_weightTwo_scalar
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))]
    (s : ℝ) (hs : 0 < s) :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    let P := normalizedPrincipalSeries 𝓘(ℝ, ℝ × ℝ × ℝ)
      (realLineParabolic 1 0) (symplecticOrthogonalSubgroup (Fin 1))
      (1 : realLineParabolic 1 0 →* PUnit.{1})
      (logRealLineCharacter 1 0)
      (Representation.trivial ℂ PUnit.{1} ℂ)
      (∅ : Finset (ℝ →ₗ[ℝ] ℝ))
      (((s : ℂ) • Algebra.linearMap ℝ ℂ) + Algebra.linearMap ℝ ℂ)
    let Q := normalizedPrincipalSeries 𝓘(ℝ, ℝ × ℝ × ℝ)
      (realLineParabolic 1 0) (symplecticOrthogonalSubgroup (Fin 1))
      (1 : realLineParabolic 1 0 →* PUnit.{1})
      (logRealLineCharacter 1 0)
      (Representation.trivial ℂ PUnit.{1} ℂ)
      (∅ : Finset (ℝ →ₗ[ℝ] ℝ))
      ((-(s : ℂ)) • Algebra.linearMap ℝ ℂ + Algebra.linearMap ℝ ℂ)
    ∃ (T : P.toRepresentation.IntertwiningMap Q.toRepresentation)
      (f2 : P.toSubmodule),
      (∀ t : ℝ, f2.val.val (rankOneSymplecticRotation t :
        Matrix.symplecticGroup (Fin 1) ℝ) = rotationMode 2 (1 : ℂ) t) ∧
      (T f2).val.val (1 : Matrix.symplecticGroup (Fin 1) ℝ) =
        (1 - (s : ℂ)) / (1 + (s : ℂ)) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  obtain ⟨T, hT, _⟩ := exists_rankOneOriginal_normalized_compact_integral n s hs
  obtain ⟨f2, hf2, hmoment⟩ :=
    exists_rankOneOriginal_weightTwo_sineMoment n s hs
  refine ⟨T, f2, hf2, ?_⟩
  have h := hT f2 (1 : symplecticOrthogonalSubgroup (Fin 1))
  have h' : (T f2).val.val (1 : Matrix.symplecticGroup (Fin 1) ℝ) =
      (centeredSineKernelMoment s 0)⁻¹ •
        (∫ t in (0 : ℝ)..Real.pi,
          ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
            f2.val.val (rankOneSymplecticRotation t :
              Matrix.symplecticGroup (Fin 1) ℝ)) := by
    simpa only [mul_one, Subgroup.coe_one] using h
  exact h'.trans hmoment
