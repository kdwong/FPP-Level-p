import ClassicalFPP.SplitSymplecticEndRankOneParabolicCurves

/-!
# Logarithmic derivatives on the original rank-one parabolic
-/

noncomputable section
open Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem real_mfderiv_id_zero :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0 (1 : ℝ) = 1 := by
  rw [mfderiv_id]
  rfl

private theorem real_mfderiv_const_zero :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ (0 : ℝ)) 0 (1 : ℝ) = 0 := by
  rw [mfderiv_const]
  rfl

/-- The logarithmic line character has derivative one on the diagonal curve. -/
theorem rankOneParabolic_log_deriv_diagonal :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
      (fun p : realLineParabolic 1 0 ↦ (logRealLineCharacter 1 0 p).toAdd)
      (rankOneParabolicDiagonal 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) rankOneParabolicDiagonal 0 1) = 1 := by
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ))
    (I'' := 𝓘(ℝ, ℝ)) (f := rankOneParabolicDiagonal)
    (g := fun p : realLineParabolic 1 0 ↦ (logRealLineCharacter 1 0 p).toAdd)
    0 (rankOneParabolic_log_smooth.mdifferentiableAt (by simp))
    (rankOneParabolicDiagonal_smooth.mdifferentiableAt (by simp)) 1
  have heq : (fun t : ℝ ↦
      (logRealLineCharacter 1 0 (rankOneParabolicDiagonal t)).toAdd) = id := by
    funext t
    exact rankOneParabolicDiagonal_log t
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun t : ℝ ↦ (logRealLineCharacter 1 0 (rankOneParabolicDiagonal t)).toAdd)
      0 1 = 1 := by
    rw [heq]
    exact real_mfderiv_id_zero
  exact hcomp.symm.trans hd

/-- The logarithmic line character has zero derivative on the unipotent curve. -/
theorem rankOneParabolic_log_deriv_unipotent :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
      (fun p : realLineParabolic 1 0 ↦ (logRealLineCharacter 1 0 p).toAdd)
      (rankOneParabolicUnipotent 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) rankOneParabolicUnipotent 0 1) = 0 := by
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ))
    (I'' := 𝓘(ℝ, ℝ)) (f := rankOneParabolicUnipotent)
    (g := fun p : realLineParabolic 1 0 ↦ (logRealLineCharacter 1 0 p).toAdd)
    0 (rankOneParabolic_log_smooth.mdifferentiableAt (by simp))
    (rankOneParabolicUnipotent_smooth.mdifferentiableAt (by simp)) 1
  have heq : (fun t : ℝ ↦
      (logRealLineCharacter 1 0 (rankOneParabolicUnipotent t)).toAdd) =
        fun _ ↦ (0 : ℝ) := by
    funext t
    exact rankOneParabolicUnipotent_log t
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun t : ℝ ↦ (logRealLineCharacter 1 0 (rankOneParabolicUnipotent t)).toAdd)
      0 1 = 0 := by
    rw [heq]
    exact real_mfderiv_const_zero
  exact hcomp.symm.trans hd

private theorem log_derivative_transport
    {p : realLineParabolic 1 0} (hp : p = 1)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (c : ℝ)
    (hv : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
      (fun q : realLineParabolic 1 0 ↦ (logRealLineCharacter 1 0 q).toAdd)
      p v = c) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
      (fun q : realLineParabolic 1 0 ↦ (logRealLineCharacter 1 0 q).toAdd)
      1 (Eq.mp (congrArg (TangentSpace 𝓘(ℝ, ℝ × ℝ)) hp) v) = c := by
  cases hp
  exact hv

/-- The diagonal tangent at the identity of the original parabolic. -/
def rankOneParabolicH :
    GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) (realLineParabolic 1 0) :=
  Eq.mp (congrArg (TangentSpace 𝓘(ℝ, ℝ × ℝ)) rankOneParabolicDiagonal_zero)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) rankOneParabolicDiagonal 0 (1 : ℝ))

/-- The upper-unipotent tangent at the identity of the original parabolic. -/
def rankOneParabolicE :
    GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) (realLineParabolic 1 0) :=
  Eq.mp (congrArg (TangentSpace 𝓘(ℝ, ℝ × ℝ)) rankOneParabolicUnipotent_zero)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) rankOneParabolicUnipotent 0 (1 : ℝ))

private theorem rankOneParabolicH_eq_curve_deriv :
    @Eq (ℝ × ℝ) rankOneParabolicH
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) rankOneParabolicDiagonal 0 (1 : ℝ)) := by
  rfl

private theorem rankOneParabolicE_eq_curve_deriv :
    @Eq (ℝ × ℝ) rankOneParabolicE
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) rankOneParabolicUnipotent 0 (1 : ℝ)) := by
  rfl

theorem rankOneParabolic_log_deriv_H :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
      (fun p : realLineParabolic 1 0 ↦ (logRealLineCharacter 1 0 p).toAdd)
      1 rankOneParabolicH = 1 := by
  exact log_derivative_transport rankOneParabolicDiagonal_zero _ 1
    rankOneParabolic_log_deriv_diagonal

theorem rankOneParabolic_log_deriv_E :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
      (fun p : realLineParabolic 1 0 ↦ (logRealLineCharacter 1 0 p).toAdd)
      1 rankOneParabolicE = 0 := by
  exact log_derivative_transport rankOneParabolicUnipotent_zero _ 0
    rankOneParabolic_log_deriv_unipotent
