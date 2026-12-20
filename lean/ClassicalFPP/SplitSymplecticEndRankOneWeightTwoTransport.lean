import ClassicalFPP.SplitSymplecticEndRankOneWeightTwoVector

/-! The same weight-two compact function extends to every split parameter. -/

noncomputable section
open ClassicalFPP.SplitSymplecticEnd ClassicalFPP.SectionThree
open Langlands.RealCoveringGroups
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_rankOneOriginal_weightTwo_vector
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))]
    (x : ℂ) :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    ∃ f : (rankOneOriginalPrincipalSeries x).toSubmodule,
      ∀ t : ℝ,
        f.val.val (rankOneSymplecticRotation t :
          Matrix.symplecticGroup (Fin 1) ℝ) =
            rotationMode 2 (1 : ℂ) t := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  obtain ⟨F, hF⟩ := exists_rankOneOriginal_compact_weightTwo n
  obtain ⟨e, he⟩ := exists_rankOneOriginal_trivialCompact_realization n x
  refine ⟨e.symm F, ?_⟩
  intro t
  have h := he (e.symm F) (rankOneSymplecticRotation t)
  rw [e.apply_symm_apply] at h
  exact h.symm.trans (hF t)
