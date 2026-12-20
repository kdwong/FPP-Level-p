import ClassicalFPP.SplitSymplecticEndRankOneLieIntegral
import ClassicalFPP.SplitSymplecticEndRankOneWeightTwoComplex

/-! The full weight-two scalar of the positive-parameter rank-one integral. -/

noncomputable section
open ClassicalFPP.SplitSymplecticEnd ClassicalFPP.SectionThree
open Langlands.RealCoveringGroups Representation
open scoped Manifold ContDiff TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 24000000

/-- The normalized rank-one integral acts on the entire weight-two vector
by `(1-s)/(1+s)`, for each positive real parameter `s`. -/
theorem exists_rankOneOriginal_weightTwo_integral_eigenvalue
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))]
    (s : ℝ) (hs : 0 < s) :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    let P := rankOneOriginalPrincipalSeries (s : ℂ)
    let Q := rankOneOriginalPrincipalSeries (-(s : ℂ))
    ∃ (T : P.toRepresentation.IntertwiningMap Q.toRepresentation)
      (f₂ : P.toSubmodule) (g₂ : Q.toSubmodule),
      (∀ (f : P.toSubmodule) (u : symplecticOrthogonalSubgroup (Fin 1)),
        (T f).val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) =
          (centeredSineKernelMoment s 0)⁻¹ •
            ∫ t in (0 : ℝ)..Real.pi,
              ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
                f.val.val ((rankOneSymplecticRotation t * u :
                  symplecticOrthogonalSubgroup (Fin 1)) :
                    Matrix.symplecticGroup (Fin 1) ℝ)) ∧
      (∀ t : ℝ, f₂.val.val (rankOneSymplecticRotation t :
        Matrix.symplecticGroup (Fin 1) ℝ) = rotationMode 2 (1 : ℂ) t) ∧
      (∀ t : ℝ, g₂.val.val (rankOneSymplecticRotation t :
        Matrix.symplecticGroup (Fin 1) ℝ) = rotationMode 2 (1 : ℂ) t) ∧
      T f₂ = ((1 - (s : ℂ)) / (1 + (s : ℂ))) • g₂ := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
    (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  obtain ⟨T, hIntegral, hLie, hnorm⟩ :=
    exists_rankOneOriginal_named_normalized_Lie_integral n s hs
  have hx : (s : ℂ) + 1 ≠ 0 := by
    intro h
    have hreal := congrArg Complex.re h
    norm_num at hreal
    linarith
  obtain ⟨f₂, g₂, hf₂, hg₂, hscalar⟩ :=
    rankOneOriginal_weightTwo_scalar_of_normalized_intertwiner
      n (s : ℂ) hx T hLie hnorm
  exact ⟨T, f₂, g₂, hIntegral, hf₂, hg₂, hscalar⟩
