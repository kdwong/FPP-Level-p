import ClassicalFPP.SectionFourPlaneRationalPair
import ClassicalFPP.SectionFourPlaneDiscreteRationalLowestCharacter
import ClassicalFPP.SectionFourPlaneRationalAdjointMatrix

/-! The lowest functional on the determinant-one isotropic orthogonal
subgroup, as an identity over every complex coefficient algebra. -/

noncomputable section

open Matrix Langlands.ClassicalAndExceptionalGroups
open scoped Matrix TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix

theorem planeOrthogonalGenericMatrix_offdiagonal_det :
    (M) 0 1 * (M).det = -(M) 0 1 ∧
      (M) 1 0 * (M).det = -(M) 1 0 := by
  have hJ : planeOrthogonalIsotropicForm.map (algebraMap ℂ O) =
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) O) := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact map_zero (algebraMap ℂ O)
    · exact map_one (algebraMap ℂ O)
    · exact map_one (algebraMap ℂ O)
    · exact map_zero (algebraMap ℂ O)
  have hf := bilinearStabilizerGenericMatrix_preserves planeOrthogonalIsotropicForm
  change (M) * planeOrthogonalIsotropicForm.map (algebraMap ℂ O) * (M).transpose =
    planeOrthogonalIsotropicForm.map (algebraMap ℂ O) at hf
  rw [hJ] at hf
  have hc : (M) 0 0 * (M) 1 1 + (M) 0 1 * (M) 1 0 = 1 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) O ↦ A 0 1) hf
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, add_comm] using h
  have h0 := planeOrthogonalGenericMatrix_row_product 0
  have h1 := planeOrthogonalGenericMatrix_row_product 1
  rw [Matrix.det_fin_two]
  constructor
  · linear_combination (2 * (M) 1 1) * h0 - (M) 0 1 * hc
  · linear_combination (2 * (M) 0 0) * h1 - (M) 1 0 * hc

/-- Determinant one forces both off-diagonal coefficients to vanish,
including over nonreduced complex coefficient algebras. -/
theorem planeOrthogonal_det_one_offdiagonal
    {B : Type*} [CommRing B] [Algebra ℂ B] (r : O →ₐ[ℂ] B)
    (hr : r (M).det = 1) : r ((M) 0 1) = 0 ∧ r ((M) 1 0) = 0 := by
  have hz (x : O) (hx : x * (M).det = -x) : r x = 0 := by
    have h := congrArg r hx
    simp only [map_mul, map_neg, hr, mul_one] at h
    have hs : (2 : ℂ) • r x = 0 := by
      rw [two_smul]
      linear_combination h
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  exact ⟨hz _ planeOrthogonalGenericMatrix_offdiagonal_det.1,
    hz _ planeOrthogonalGenericMatrix_offdiagonal_det.2⟩

theorem planeDiscreteLowestFunctional_special_orthogonal
    {B : Type*} [CommRing B] [Algebra ℂ B] (r : O →ₐ[ℂ] B)
    (hr : r (M).det = 1) (k : ℕ) (hk : 0 < k) :
    (TensorProduct.map planeDiscreteLowestFunctional r.toLinearMap).comp
        (planeDiscreteRationalCompactCoact k) =
      ((TensorProduct.mk ℂ ℂ B).flip (r ((M) 0 0) ^ k)).comp
        planeDiscreteLowestFunctional :=
  planeDiscreteLowestFunctional_rational_restriction r
    (planeOrthogonal_det_one_offdiagonal r hr).1 k hk

/-- Fixing the compact Cartan generator forces the determinant-one
component of the full orthogonal plane group. -/
theorem planeOrthogonal_det_one_of_fixed_H
    {B : Type*} [CommRing B] [Algebra ℂ B] (r : O →ₐ[ℂ] B)
    (hH : TensorProduct.map LinearMap.id r.toLinearMap
      (planeOrthogonalAdjoint.coact planeH) = planeH ⊗ₜ[ℂ] (1 : B)) :
    r (M).det = 1 := by
  rw [planeOrthogonalAdjoint_H, TensorProduct.map_tmul, LinearMap.id_apply] at hH
  have h := congrArg (fun t : planeLie ⊗[ℂ] B ↦
    matrixScalarExtension planeIsotropicLieMatrix t 0 0) hH
  simp only [matrixScalarExtension_tmul, planeIsotropicLieMatrix_H] at h
  change r (M).det * algebraMap ℂ B 1 = 1 * algebraMap ℂ B 1 at h
  simpa only [map_one, mul_one, one_mul] using h

theorem planeDiscreteLowestFunctional_fixed_Cartan
    {B : Type*} [CommRing B] [Algebra ℂ B] (r : O →ₐ[ℂ] B)
    (hH : TensorProduct.map LinearMap.id r.toLinearMap
      (planeOrthogonalAdjoint.coact planeH) = planeH ⊗ₜ[ℂ] (1 : B))
    (k : ℕ) (hk : 0 < k) :
    (TensorProduct.map planeDiscreteLowestFunctional r.toLinearMap).comp
        (planeDiscreteRationalCompactCoact k) =
      ((TensorProduct.mk ℂ ℂ B).flip (r ((M) 0 0) ^ k)).comp
        planeDiscreteLowestFunctional :=
  planeDiscreteLowestFunctional_special_orthogonal r
    (planeOrthogonal_det_one_of_fixed_H r hH) k hk

end ClassicalFPP.SectionFour.RealPlane
