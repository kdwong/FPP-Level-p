import ClassicalFPP.SplitSymplecticEndActiveShearComplex
import ClassicalFPP.SectionFourCompactOriginalAdjoint

/-! The active shear transports real symplectic tangent matrices to the
complex end-line parabolic Lie algebra. -/

noncomputable section

open Matrix
open scoped Matrix
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

private def activeShearComplexGroup (m : ℕ) :
    Matrix.symplecticGroup (Fin (m + 1)) ℂ :=
  ⟨(activeShearMatrix (m + 1) 0).map (algebraMap ℝ ℂ),
    SymplecticGroup.map_mem
      (activeShearMatrix_mem_symplectic (m + 1) 0) (algebraMap ℝ ℂ)⟩

private def activeShearComplexInverseGroup (m : ℕ) :
    Matrix.symplecticGroup (Fin (m + 1)) ℂ :=
  ⟨(activeShearInverseMatrix (m + 1) 0).map (algebraMap ℝ ℂ),
    SymplecticGroup.map_mem
      (activeShearInverseMatrix_mem_symplectic (m + 1) 0) (algebraMap ℝ ℂ)⟩

private theorem activeShearComplexInverseGroup_eq (m : ℕ) :
    activeShearComplexInverseGroup m =
      (activeShearComplexGroup m)⁻¹ := by
  apply (mul_right_cancel (b := activeShearComplexGroup m))
  rw [inv_mul_cancel]
  apply Subtype.ext
  change (activeShearInverseMatrix (m + 1) 0).map (algebraMap ℝ ℂ) *
    (activeShearMatrix (m + 1) 0).map (algebraMap ℝ ℂ) = 1
  rw [← Matrix.map_mul, activeShearInverseMatrix_mul]
  simp

theorem activeShearComplexTangent_mem_symplectic (m : ℕ)
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
    (hY : Y ∈ LieAlgebra.Symplectic.sp (Fin (m + 1)) ℝ) :
    activeShearComplexTangent m Y ∈
      LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ := by
  let X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℝ := ⟨Y, hY⟩
  have h := ClassicalFPP.SectionFour.symplecticLie_conjugation_mem
    (activeShearComplexGroup m)
    (ClassicalFPP.SectionFour.symplecticRealInclusion X)
  have hX : (ClassicalFPP.SectionFour.symplecticRealInclusion X).val =
      Y.map (algebraMap ℝ ℂ) := by
    ext i j
    simp [X, ClassicalFPP.SectionFour.symplecticRealInclusion,
      RCLike.algebraMap_eq_ofReal]
  have hinv : ((activeShearComplexGroup m)⁻¹).val =
      (activeShearInverseMatrix (m + 1) 0).map (algebraMap ℝ ℂ) := by
    rw [← activeShearComplexInverseGroup_eq]
    rfl
  rw [hX, hinv] at h
  change (activeShearMatrix (m + 1) 0).map (algebraMap ℝ ℂ) *
    Y.map (algebraMap ℝ ℂ) *
      (activeShearInverseMatrix (m + 1) 0).map (algebraMap ℝ ℂ) ∈
        LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ at h
  simpa only [activeShearComplexTangent, Matrix.map_mul] using h

theorem activeShearComplexTangent_mem_stabilizer (m : ℕ)
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
    (b : ℝ)
    (hYsp : Y ∈ LieAlgebra.Symplectic.sp (Fin (m + 1)) ℝ)
    (hYline : Y *ᵥ (Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℝ)) =
      b • Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℝ)) :
    activeShearComplexTangent m Y ∈ endLineStabilizer 0 :=
  ⟨activeShearComplexTangent_mem_symplectic m Y hYsp,
    (algebraMap ℝ ℂ) b,
    activeShearComplexTangent_line m Y b hYline⟩

end ClassicalFPP.SplitSymplecticEnd
