import ClassicalFPP.SectionFourPlaneIsotropicBasis

/-! Conjugation and inverse matrices in the specified isotropic frame. -/

noncomputable section

open Matrix
open scoped Matrix

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFour.RealPlane

variable {B : Type*} [CommRing B] [Algebra ℂ B]

local notation "S" => planeIsotropicChange.map (algebraMap ℂ B)
local notation "T" => planeIsotropicChangeInverse.map (algebraMap ℂ B)
local notation "J" => planeOrthogonalIsotropicForm.map (algebraMap ℂ B)

theorem planeIsotropicChange_scalar_inverse : (T) * (S) = 1 := by
  rw [← Matrix.map_mul, planeIsotropicChange_inverse_mul]
  exact Matrix.map_one _ (map_zero _) (map_one _)

/-- The inverse of the isotropic matrix is the isotropic form times
its transpose times the isotropic form. -/
theorem planeIsotropicChange_transpose_inverse
    (A : Matrix (Fin 2) (Fin 2) B) (hA : A.transpose * A = 1) :
    (T) * A.transpose * (S) = (J) * ((T) * A * (S)).transpose * (J) := by
  have hTS : (T) * (S) = 1 := planeIsotropicChange_scalar_inverse
  have hST : (S) * (T) = 1 := mul_eq_one_comm.mp hTS
  have hAr : A * A.transpose = 1 := mul_eq_one_comm.mp hA
  have hJ : (J) * (J) = 1 := by
    have h : planeOrthogonalIsotropicForm * planeOrthogonalIsotropicForm = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [planeOrthogonalIsotropicForm, Matrix.mul_fin_two]
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  let Y := (T) * A * (S)
  have hleft : Y * ((T) * A.transpose * (S)) = 1 := by
    change ((T) * A * (S)) * ((T) * A.transpose * (S)) = 1
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (S) (T), hST, Matrix.one_mul,
      ← Matrix.mul_assoc A A.transpose, hAr, Matrix.one_mul, hTS]
  have hright : Y * ((J) * Y.transpose * (J)) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      planeIsotropicChange_preserves A hA, hJ]
  calc
    (T) * A.transpose * (S) = ((T) * A.transpose * (S)) *
        (Y * ((J) * Y.transpose * (J))) := by rw [hright, Matrix.mul_one]
    _ = (J) * Y.transpose * (J) := by
      rw [← Matrix.mul_assoc, mul_eq_one_comm.mp hleft, Matrix.one_mul]

theorem planeIsotropicChange_conjugation
    (A X : Matrix (Fin 2) (Fin 2) B) (hA : A.transpose * A = 1) :
    (T) * (A * X * A.transpose) * (S) =
      ((T) * A * (S)) * ((T) * X * (S)) *
        ((J) * ((T) * A * (S)).transpose * (J)) := by
  rw [← planeIsotropicChange_transpose_inverse A hA]
  have hTS : (T) * (S) = 1 := planeIsotropicChange_scalar_inverse
  have hST : (S) * (T) = 1 := mul_eq_one_comm.mp hTS
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (S) (T), hST, Matrix.one_mul]

end ClassicalFPP.SectionFour.RealPlane
