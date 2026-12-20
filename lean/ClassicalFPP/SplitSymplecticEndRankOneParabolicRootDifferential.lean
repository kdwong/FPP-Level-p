import ClassicalFPP.SplitSymplecticEndRankOneParabolicTangent

/-!
# Root differentials of the original rank-one parabolic curves
-/

noncomputable section
open Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open scoped Manifold ContDiff
set_option autoImplicit false

theorem rankOneSymplecticDiagonal_curve_deriv :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    @Eq (ℝ × ℝ × ℝ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun t : ℝ ↦ real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
        (sl2Diagonal t)) 0 1) (rankOneSymplecticRootLieHom sl2H) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  have hgen : @Eq (ℝ × ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2Diagonal 0 1)
      (sl2TangentLieEquiv.symm sl2H) := by
    apply sl2TangentLieEquiv.injective
    exact sl2TangentLinearEquiv_diagonal_generator.trans
      (sl2TangentLieEquiv.apply_symm_apply _).symm
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ))
    (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (f := sl2Diagonal)
    (g := real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom) 0
    (rankOneSymplecticSL2_inverse_smooth.mdifferentiableAt (by simp))
    (contMDiff_sl2Diagonal.mdifferentiableAt (by simp)) 1
  change @Eq (ℝ × ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun t : ℝ ↦ real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
          (sl2Diagonal t)) 0 1)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
          (sl2Diagonal 0)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2Diagonal 0 1)) at hcomp
  rw [hgen] at hcomp
  have hb : @Eq (ℝ × ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
          (sl2Diagonal 0) (sl2TangentLieEquiv.symm sl2H))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
          1 (sl2TangentLieEquiv.symm sl2H)) :=
    congrArg (fun g : RealCoveringGroup.RealSL 2 ↦
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom g
        (sl2TangentLieEquiv.symm sl2H) : ℝ × ℝ × ℝ)) sl2Diagonal_zero
  have hroot := rankOneSymplecticRootLieHom_eq_mfderiv
    (sl2TangentLieEquiv.symm sl2H)
  simpa only [sl2TangentLieEquiv.apply_symm_apply] using hcomp.trans (hb.trans hroot)

theorem rankOneSymplecticUnipotent_curve_deriv :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    @Eq (ℝ × ℝ × ℝ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun t : ℝ ↦ real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
        (sl2Unipotent t)) 0 1) (rankOneSymplecticRootLieHom sl2E) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  have hgen : @Eq (ℝ × ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2Unipotent 0 1)
      (sl2TangentLieEquiv.symm sl2E) := by
    apply sl2TangentLieEquiv.injective
    exact sl2TangentLieEquiv_unipotent_generator.trans
      (sl2TangentLieEquiv.apply_symm_apply _).symm
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ))
    (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (f := sl2Unipotent)
    (g := real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom) 0
    (rankOneSymplecticSL2_inverse_smooth.mdifferentiableAt (by simp))
    (contMDiff_sl2Unipotent.mdifferentiableAt (by simp)) 1
  change @Eq (ℝ × ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun t : ℝ ↦ real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
          (sl2Unipotent t)) 0 1)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
          (sl2Unipotent 0)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2Unipotent 0 1)) at hcomp
  rw [hgen] at hcomp
  have hb : @Eq (ℝ × ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
          (sl2Unipotent 0) (sl2TangentLieEquiv.symm sl2E))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
          1 (sl2TangentLieEquiv.symm sl2E)) :=
    congrArg (fun g : RealCoveringGroup.RealSL 2 ↦
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom g
        (sl2TangentLieEquiv.symm sl2E) : ℝ × ℝ × ℝ)) sl2Unipotent_zero
  have hroot := rankOneSymplecticRootLieHom_eq_mfderiv
    (sl2TangentLieEquiv.symm sl2E)
  simpa only [sl2TangentLieEquiv.apply_symm_apply] using hcomp.trans (hb.trans hroot)

/-- The diagonal tangent of the original parabolic maps to the standard
diagonal root generator in the symplectic group. -/
theorem rankOneParabolicH_inclusion_deriv :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    @Eq (ℝ × ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (Subgroup.subtype (realLineParabolic 1 0)) 1 rankOneParabolicH)
      (rankOneSymplecticRootLieHom sl2H) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ))
    (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (f := rankOneParabolicDiagonal)
    (g := Subgroup.subtype (realLineParabolic 1 0)) 0
    (rankOneParabolic_inclusion_smooth.mdifferentiableAt (by simp))
    (rankOneParabolicDiagonal_smooth.mdifferentiableAt (by simp)) 1
  change @Eq (ℝ × ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun t : ℝ ↦ (rankOneParabolicDiagonal t).val) 0 1)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (Subgroup.subtype (realLineParabolic 1 0))
          (rankOneParabolicDiagonal 0)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) rankOneParabolicDiagonal 0 1)) at hc
  have hcurve : (fun t : ℝ ↦ (rankOneParabolicDiagonal t).val) =
      (fun t : ℝ ↦ real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
        (sl2Diagonal t)) := by
    funext t
    rfl
  rw [hcurve] at hc
  have hb : @Eq (ℝ × ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (Subgroup.subtype (realLineParabolic 1 0))
          (rankOneParabolicDiagonal 0)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) rankOneParabolicDiagonal 0 1))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (Subgroup.subtype (realLineParabolic 1 0)) 1 rankOneParabolicH) := by
    rw [rankOneParabolicDiagonal_zero]
    rfl
  exact hb.symm.trans (hc.symm.trans rankOneSymplecticDiagonal_curve_deriv)

/-- The unipotent tangent of the original parabolic maps to the standard
upper-root generator in the symplectic group. -/
theorem rankOneParabolicE_inclusion_deriv :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    @Eq (ℝ × ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (Subgroup.subtype (realLineParabolic 1 0)) 1 rankOneParabolicE)
      (rankOneSymplecticRootLieHom sl2E) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ))
    (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (f := rankOneParabolicUnipotent)
    (g := Subgroup.subtype (realLineParabolic 1 0)) 0
    (rankOneParabolic_inclusion_smooth.mdifferentiableAt (by simp))
    (rankOneParabolicUnipotent_smooth.mdifferentiableAt (by simp)) 1
  change @Eq (ℝ × ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun t : ℝ ↦ (rankOneParabolicUnipotent t).val) 0 1)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (Subgroup.subtype (realLineParabolic 1 0))
          (rankOneParabolicUnipotent 0)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) rankOneParabolicUnipotent 0 1)) at hc
  have hcurve : (fun t : ℝ ↦ (rankOneParabolicUnipotent t).val) =
      (fun t : ℝ ↦ real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
        (sl2Unipotent t)) := by
    funext t
    rfl
  rw [hcurve] at hc
  have hb : @Eq (ℝ × ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (Subgroup.subtype (realLineParabolic 1 0))
          (rankOneParabolicUnipotent 0)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) rankOneParabolicUnipotent 0 1))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (Subgroup.subtype (realLineParabolic 1 0)) 1 rankOneParabolicE) := by
    rw [rankOneParabolicUnipotent_zero]
    rfl
  exact hb.symm.trans (hc.symm.trans rankOneSymplecticUnipotent_curve_deriv)
