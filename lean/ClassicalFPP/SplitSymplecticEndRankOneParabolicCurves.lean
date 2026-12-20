import ClassicalFPP.SplitSymplecticEndRankOneCompactRotationSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2DiagonalDifferential

/-!
# Diagonal and unipotent curves in the original rank-one parabolic

The standard one-parameter subgroups of the upper-triangular special-linear
group are transported to the original symplectic line parabolic.
-/

noncomputable section
open Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open scoped Manifold ContDiff

set_option autoImplicit false

/-- The diagonal curve inside the original rank-one line parabolic. -/
def rankOneParabolicDiagonal (t : ℝ) : realLineParabolic 1 0 :=
  ⟨real_symplectic_fin_one_SL2_homeomorph.symm (sl2Diagonal t), by
    rw [rank_one_real_line_parabolic_iff_SL2_upper_triangular]
    rw [real_symplectic_fin_one_SL2_homeomorph.apply_symm_apply]
    simp [sl2Diagonal, Matrix.SpecialLinearGroup.diag2_coe']⟩

/-- The upper-unipotent curve inside the original rank-one line parabolic. -/
def rankOneParabolicUnipotent (t : ℝ) : realLineParabolic 1 0 :=
  ⟨real_symplectic_fin_one_SL2_homeomorph.symm (sl2Unipotent t), by
    rw [rank_one_real_line_parabolic_iff_SL2_upper_triangular]
    rw [real_symplectic_fin_one_SL2_homeomorph.apply_symm_apply]
    simp [sl2Unipotent, Matrix.SpecialLinearGroup.transvection_coe, Matrix.single]⟩

@[simp] theorem rankOneParabolicDiagonal_zero :
    rankOneParabolicDiagonal 0 = 1 := by
  apply Subtype.ext
  apply real_symplectic_fin_one_SL2_homeomorph.injective
  simp [rankOneParabolicDiagonal]

@[simp] theorem rankOneParabolicUnipotent_zero :
    rankOneParabolicUnipotent 0 = 1 := by
  apply Subtype.ext
  apply real_symplectic_fin_one_SL2_homeomorph.injective
  simp [rankOneParabolicUnipotent]

theorem rankOneParabolicDiagonal_coordinates (t : ℝ) :
    (rankOneParabolicCoordHomeomorph (rankOneParabolicDiagonal t)).val =
      (Real.exp t, 0) := by
  change (((real_symplectic_fin_one_SL2_homeomorph (rankOneParabolicDiagonal t).val).val
      0 0), ((real_symplectic_fin_one_SL2_homeomorph (rankOneParabolicDiagonal t).val).val
      0 1)) = (Real.exp t, 0)
  simp [rankOneParabolicDiagonal, sl2Diagonal, Matrix.SpecialLinearGroup.diag2_coe']

theorem rankOneParabolicUnipotent_coordinates (t : ℝ) :
    (rankOneParabolicCoordHomeomorph (rankOneParabolicUnipotent t)).val =
      (1, t) := by
  change (((real_symplectic_fin_one_SL2_homeomorph (rankOneParabolicUnipotent t).val).val
      0 0), ((real_symplectic_fin_one_SL2_homeomorph (rankOneParabolicUnipotent t).val).val
      0 1)) = (1, t)
  simp [rankOneParabolicUnipotent, sl2Unipotent,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.single]

theorem rankOneParabolicDiagonal_smooth :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ rankOneParabolicDiagonal := by
  apply ContMDiff.of_comp_isOpenEmbedding rankOneParabolicCoordinates_isOpenEmbedding
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun t : ℝ ↦ (Real.exp t, (0 : ℝ))) :=
    Real.contDiff_exp.contMDiff.prodMk_space contMDiff_const
  have heq : (fun t : ℝ ↦
      (rankOneParabolicCoordHomeomorph (rankOneParabolicDiagonal t)).val) =
      (fun t : ℝ ↦ (Real.exp t, (0 : ℝ))) := by
    funext t
    exact rankOneParabolicDiagonal_coordinates t
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
    (fun t : ℝ ↦ (rankOneParabolicCoordHomeomorph (rankOneParabolicDiagonal t)).val)
  rw [heq]
  exact h

theorem rankOneParabolicUnipotent_smooth :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ rankOneParabolicUnipotent := by
  apply ContMDiff.of_comp_isOpenEmbedding rankOneParabolicCoordinates_isOpenEmbedding
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun t : ℝ ↦ ((1 : ℝ), t)) :=
    contMDiff_const.prodMk_space contMDiff_id
  have heq : (fun t : ℝ ↦
      (rankOneParabolicCoordHomeomorph (rankOneParabolicUnipotent t)).val) =
      (fun t : ℝ ↦ ((1 : ℝ), t)) := by
    funext t
    exact rankOneParabolicUnipotent_coordinates t
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
    (fun t : ℝ ↦ (rankOneParabolicCoordHomeomorph (rankOneParabolicUnipotent t)).val)
  rw [heq]
  exact h

/-- The active-line logarithm is the diagonal parameter. -/
theorem rankOneParabolicDiagonal_log (t : ℝ) :
    (logRealLineCharacter 1 0 (rankOneParabolicDiagonal t)).toAdd = t := by
  change Real.log
    ((rankOneParabolicCoordHomeomorph (rankOneParabolicDiagonal t)).val.1) = t
  rw [rankOneParabolicDiagonal_coordinates]
  exact Real.log_exp t

/-- The active-line logarithm vanishes on the upper-unipotent curve. -/
theorem rankOneParabolicUnipotent_log (t : ℝ) :
    (logRealLineCharacter 1 0 (rankOneParabolicUnipotent t)).toAdd = 0 := by
  change Real.log
    ((rankOneParabolicCoordHomeomorph (rankOneParabolicUnipotent t)).val.1) = 0
  rw [rankOneParabolicUnipotent_coordinates]
  exact Real.log_one
