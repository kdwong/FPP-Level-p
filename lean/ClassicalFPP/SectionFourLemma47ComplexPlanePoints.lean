import ClassicalFPP.SectionFourPlaneDiscreteRationalCompactPoints
import ClassicalFPP.SectionFourPlaneOrthogonalRelations

/-! The rotation and reflection components of the complex orthogonal plane. -/

noncomputable section

open Matrix WithConv Langlands.ClassicalAndExceptionalGroups
open scoped Matrix TensorProduct RingTheory.LinearMap

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "Q" => planeOrthogonalIsotropicForm
local notation "M" => planeOrthogonalGenericMatrix
local notation "Pts" => WithConv (O →ₐ[ℂ] ℂ)

theorem planeOrthogonalPoint_mul_matrix (p q : Pts) :
    (M).map (p * q).ofConv = (M).map p.ofConv * (M).map q.ofConv := by
  ext i j
  rw [Matrix.map_apply, Matrix.mul_apply, AlgHom.convMul_apply, planeOrthogonalGenericMatrix_comul]
  simp only [map_sum, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro k _
  rfl

/-- The identity of the diagonal plane subgroup is the original
orthogonal counit. -/
theorem planeOrthogonalDiagonalPoint_one : planeOrthogonalDiagonalPoint 1 = (1 : Pts).ofConv := by
  apply bilinearStabilizerCoordinate_ext ℂ (Q)
  change (M).map (planeOrthogonalDiagonalPoint 1) = (M).map (Bialgebra.counitAlgHom ℂ O)
  rw [planeOrthogonalDiagonalPoint_matrix]
  ext i j
  change planeOrthogonalDiagonalMatrix 1 i j = Coalgebra.counit (R := ℂ) ((M) i j)
  rw [planeOrthogonalGenericMatrix_counit]
  fin_cases i <;> fin_cases j <;> simp [planeOrthogonalDiagonalMatrix, Matrix.one_apply]

private theorem planePoint_relations (p : O →ₐ[ℂ] ℂ) :
    p ((M) 0 0) * p ((M) 1 1) + p ((M) 0 1) * p ((M) 1 0) = 1 ∧
    p ((M) 0 0) * p ((M) 0 1) = 0 ∧
    p ((M) 0 0) * p ((M) 1 0) = 0 ∧
    p ((M) 1 0) * p ((M) 1 1) = 0 := by
  exact ⟨by simpa only [map_add, map_mul, map_one] using
      congrArg p planeOrthogonalGenericMatrix_opposite_sum,
    by simpa only [map_mul, map_zero] using congrArg p (planeOrthogonalGenericMatrix_row_product 0),
    by simpa only [map_mul, map_zero] using congrArg p (planeOrthogonalGenericMatrix_column_product 0),
    by simpa only [map_mul, map_zero] using congrArg p (planeOrthogonalGenericMatrix_row_product 1)⟩

/-- Every complex point of the orthogonal plane lies in the diagonal
torus or in its translate by the coordinate reflection. -/
theorem planeOrthogonalPoint_diagonal_or_reflected (p : O →ₐ[ℂ] ℂ) :
    ∃ z : ℂˣ, p = planeOrthogonalDiagonalPoint z ∨
      p = (toConv (planeOrthogonalDiagonalPoint z) * toConv planeOrthogonalReflectionPoint).ofConv := by
  obtain ⟨h, hab, hac, hcd⟩ := planePoint_relations p
  by_cases ha : p ((M) 0 0) = 0
  · have hbc : p ((M) 0 1) * p ((M) 1 0) = 1 := by
      simpa only [ha, zero_mul, zero_add] using h
    have hc : p ((M) 1 0) ≠ 0 := by
      intro he
      rw [he, mul_zero] at hbc
      exact zero_ne_one hbc
    have hd : p ((M) 1 1) = 0 := (mul_eq_zero.mp hcd).resolve_left hc
    let z : ℂˣ := ⟨p ((M) 0 1), p ((M) 1 0), hbc, mul_comm _ _ |>.trans hbc⟩
    refine ⟨z, Or.inr ?_⟩
    apply bilinearStabilizerCoordinate_ext ℂ (Q)
    change (M).map p =
      (M).map (toConv (planeOrthogonalDiagonalPoint z) * toConv planeOrthogonalReflectionPoint).ofConv
    rw [planeOrthogonalPoint_mul_matrix]
    change (M).map p = (M).map (planeOrthogonalDiagonalPoint z) * (M).map planeOrthogonalReflectionPoint
    rw [planeOrthogonalDiagonalPoint_matrix, planeOrthogonalReflectionPoint_matrix]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [planeOrthogonalDiagonalMatrix, planeOrthogonalIsotropicForm,
        Matrix.mul_apply, Fin.sum_univ_two] using ha
    · simp [planeOrthogonalDiagonalMatrix, planeOrthogonalIsotropicForm, z,
        Matrix.mul_apply, Fin.sum_univ_two]
    · simp [planeOrthogonalDiagonalMatrix, planeOrthogonalIsotropicForm, z,
        Matrix.mul_apply, Fin.sum_univ_two]
    · simpa [planeOrthogonalDiagonalMatrix, planeOrthogonalIsotropicForm,
        Matrix.mul_apply, Fin.sum_univ_two] using hd
  · have hb : p ((M) 0 1) = 0 := (mul_eq_zero.mp hab).resolve_left ha
    have hc : p ((M) 1 0) = 0 := (mul_eq_zero.mp hac).resolve_left ha
    have had : p ((M) 0 0) * p ((M) 1 1) = 1 := by
      simpa only [hb, zero_mul, add_zero] using h
    let z : ℂˣ := ⟨p ((M) 0 0), p ((M) 1 1), had, mul_comm _ _ |>.trans had⟩
    refine ⟨z, Or.inl ?_⟩
    apply bilinearStabilizerCoordinate_ext ℂ (Q)
    change (M).map p = (M).map (planeOrthogonalDiagonalPoint z)
    rw [planeOrthogonalDiagonalPoint_matrix]
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hb
    · exact hc
    · rfl

end ClassicalFPP.SectionFour.RealPlane
