import ClassicalFPP.SectionFourTrivialPlaneOrthogonalTypes

noncomputable section

open Matrix WithConv

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

open RealPlane

/-- The reflection in the plane acts by the diagonal matrix with entries
(1,-1,1) in the active coordinates, fixing the line. -/
theorem planeNativeFineMatrix_reflection :
    planeNativeFineMatrix (toConv planeOrthogonalReflectionPoint) 1 =
      Matrix.diagonal ![1,(-1 : ℂ),1] := by
  have hPlane : planeIsotropicChange *
      planeOrthogonalGenericMatrix.map planeOrthogonalReflectionPoint * planeIsotropicChangeInverse =
      Matrix.diagonal ![1,(-1 : ℂ)] := by
    rw [planeOrthogonalReflectionPoint_matrix]
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [planeIsotropicChange,planeIsotropicChangeInverse,planeOrthogonalIsotropicForm,
        Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  rw [planeNativeFineMatrix]
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (planeIsotropicChange *
      planeOrthogonalGenericMatrix.map planeOrthogonalReflectionPoint * planeIsotropicChangeInverse)
      0 0 (Matrix.diagonal fun _ : Fin 1 ↦ (1 : ℂ))) = _
  rw [hPlane]
  have h₀ : finSumFinEquiv.symm (0 : Fin 3) = (Sum.inl 0 : Fin 2 ⊕ Fin 1) := rfl
  have h₁ : finSumFinEquiv.symm (1 : Fin 3) = (Sum.inl 1 : Fin 2 ⊕ Fin 1) := rfl
  have h₂ : finSumFinEquiv.symm (⟨2, by decide⟩ : Fin 3) = (Sum.inr 0 : Fin 2 ⊕ Fin 1) := rfl
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.reindex_apply,Matrix.submatrix_apply,h₀,h₁,h₂,Matrix.diagonal_apply]

/-- The native plane reflection negates the compact Cartan element. -/
theorem planeNativeReflection_conj_cartanH :
    (Matrix.diagonal ![1,(-1 : ℂ),1]) * cartanH.val *
      (Matrix.diagonal ![1,(-1 : ℂ),1]) = -cartanH.val := by
  rw [cartanH_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.I_sq]

end ClassicalFPP.SectionFour
