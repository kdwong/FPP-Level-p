import ClassicalFPP.SplitSymplecticEndRankOneParabolicRootDifferential

/-! The diagonal and upper-unipotent tangents form a basis of the original
rank-one parabolic Lie algebra in its explicit upper-row coordinates. -/

noncomputable section
open Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open scoped Manifold ContDiff

private def coord (p : realLineParabolic 1 0) : ℝ × ℝ :=
  (rankOneParabolicCoordHomeomorph p).val

private theorem coord_mfderiv :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) coord 1 =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  exact mfderiv_extChartAt_self

/-- The upper-unipotent tangent has coordinates `(0,1)`. -/
theorem rankOneParabolicE_coordinates : rankOneParabolicE = ((0 : ℝ), 1) := by
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ coord :=
    contMDiff_isOpenEmbedding rankOneParabolicCoordinates_isOpenEmbedding
  have h := mfderiv_comp_apply (f := rankOneParabolicUnipotent)
    (g := coord) 0 (hc.mdifferentiableAt (by simp))
    (rankOneParabolicUnipotent_smooth.mdifferentiableAt (by simp)) (1 : ℝ)
  have heq : (coord ∘ rankOneParabolicUnipotent) =
      (fun t : ℝ ↦ ((1 : ℝ), t)) := by
    funext t
    exact rankOneParabolicUnipotent_coordinates t
  rw [heq, rankOneParabolicUnipotent_zero, coord_mfderiv] at h
  simp only at h
  have hr : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun t : ℝ ↦ ((1 : ℝ), t)) 0 (1 : ℝ) = (0, 1) := by
    rw [mfderiv_eq_fderiv]
    rw [(hasFDerivAt_prodMk_right (1 : ℝ) (0 : ℝ)).fderiv]
    rfl
  exact h.symm.trans hr

/-- The diagonal tangent has coordinates `(1,0)`. -/
theorem rankOneParabolicH_coordinates : rankOneParabolicH = ((1 : ℝ), 0) := by
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ coord :=
    contMDiff_isOpenEmbedding rankOneParabolicCoordinates_isOpenEmbedding
  have h := mfderiv_comp_apply (f := rankOneParabolicDiagonal)
    (g := coord) 0 (hc.mdifferentiableAt (by simp))
    (rankOneParabolicDiagonal_smooth.mdifferentiableAt (by simp)) (1 : ℝ)
  have heq : (coord ∘ rankOneParabolicDiagonal) =
      (fun t : ℝ ↦ (Real.exp t, (0 : ℝ))) := by
    funext t
    exact rankOneParabolicDiagonal_coordinates t
  rw [heq, rankOneParabolicDiagonal_zero, coord_mfderiv] at h
  simp only at h
  have hr : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun t : ℝ ↦ (Real.exp t, (0 : ℝ))) 0 (1 : ℝ) = (1, 0) := by
    rw [mfderiv_eq_fderiv]
    rw [((Real.hasDerivAt_exp 0).hasFDerivAt.prodMk
      (hasFDerivAt_const (0 : ℝ) (0 : ℝ))).fderiv]
    rw [Real.exp_zero]
    change ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) (1 : ℝ),
      (0 : ℝ)) = (1, 0)
    exact Prod.ext (by simp [ContinuousLinearMap.toSpanSingleton_apply]) rfl
  exact h.symm.trans hr

/-- Every tangent of the original rank-one parabolic is a real linear
combination of its diagonal and upper-unipotent tangents. -/
theorem rankOneParabolic_tangent_decomposition
    (Y : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) (realLineParabolic 1 0)) :
    ∃ a c : ℝ, Y = a • rankOneParabolicH + c • rankOneParabolicE := by
  refine ⟨Y.1, Y.2, ?_⟩
  rw [rankOneParabolicH_coordinates, rankOneParabolicE_coordinates]
  rcases Y with ⟨a, c⟩
  change (a, c) = (a * 1 + c * 0, a * 0 + c * 1)
  simp

