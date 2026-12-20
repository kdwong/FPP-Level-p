import ClassicalFPP.RationalCoefficientBasisChange
import ClassicalFPP.SectionFourPlaneDiscreteRationalCompact

/-! The positive and negative isotropic axes in the actual real plane. -/

noncomputable section

open Module Matrix TauCeti.Comodule
open scoped Matrix TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour.RealPlane

/-- The columns are the eigenvectors (1,i) and (1,-i) of planeH. -/
def planeIsotropicEquiv : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![v 0 + v 1, Complex.I * (v 0 - v 1)]
  invFun v := ![(v 0 - Complex.I * v 1) / 2, (v 0 + Complex.I * v 1) / 2]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' z v := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by
    ext i
    fin_cases i <;> simp <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
  right_inv v := by
    ext i
    fin_cases i <;> simp <;> ring_nf <;> norm_num [Complex.I_sq]

def planeIsotropicBasis : Basis (Fin 2) ℂ (Fin 2 → ℂ) :=
  (Pi.basisFun ℂ (Fin 2)).map planeIsotropicEquiv

def planeIsotropicChange : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; Complex.I, -Complex.I]

def planeIsotropicChangeInverse : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2, -Complex.I / 2; 1 / 2, Complex.I / 2]

theorem planeIsotropicBasis_change :
    (Pi.basisFun ℂ (Fin 2)).toMatrix planeIsotropicBasis = planeIsotropicChange := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Basis.toMatrix_apply, planeIsotropicBasis, planeIsotropicEquiv,
      planeIsotropicChange, Pi.basisFun_apply, Pi.single_apply]

theorem planeIsotropicBasis_change_inverse :
    planeIsotropicBasis.toMatrix (Pi.basisFun ℂ (Fin 2)) =
      planeIsotropicChangeInverse := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Basis.toMatrix_apply, planeIsotropicBasis, planeIsotropicEquiv,
      planeIsotropicChangeInverse, Pi.basisFun_apply, Pi.single_apply]

theorem planeIsotropicChange_inverse_mul :
    planeIsotropicChangeInverse * planeIsotropicChange = 1 := by
  rw [← planeIsotropicBasis_change, ← planeIsotropicBasis_change_inverse]
  exact Basis.toMatrix_mul_toMatrix_flip _ _

/-- The change of basis sends the isotropic form to twice the Euclidean form. -/
theorem planeIsotropicChange_form :
    planeIsotropicChange * planeOrthogonalIsotropicForm * planeIsotropicChange.transpose =
      (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [planeIsotropicChange, planeOrthogonalIsotropicForm, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.transpose_apply, Complex.I_sq] <;>
        ring_nf <;> norm_num [Complex.I_sq]

/-- A diagonal tangent in the isotropic basis has the specified compact
Cartan image in the original traceless plane algebra. -/
theorem planeIsotropicChange_traceless (X : Matrix (Fin 2) (Fin 2) ℂ) (a : ℂ)
    (hX : planeIsotropicChangeInverse * X * planeIsotropicChange =
      Matrix.diagonal ![a, -a]) :
    planeTracelessProjection X = a • planeH := by
  have hST : planeIsotropicChange * planeIsotropicChangeInverse = 1 :=
    mul_eq_one_comm.mp planeIsotropicChange_inverse_mul
  have he : X = a • planeH.val := by
    calc
      X = planeIsotropicChange * (planeIsotropicChangeInverse * X * planeIsotropicChange) *
          planeIsotropicChangeInverse := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc planeIsotropicChange
          planeIsotropicChangeInverse, hST, Matrix.one_mul, Matrix.mul_one]
      _ = planeIsotropicChange * Matrix.diagonal ![a, -a] *
          planeIsotropicChangeInverse := by rw [hX]
      _ = a • planeH.val := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [planeIsotropicChange, planeIsotropicChangeInverse, planeH,
            Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
            Matrix.diagonal_apply] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
  rw [he, map_smul]
  congr 1
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeTracelessProjection, planeH]

variable {B : Type*} [CommRing B] [Algebra ℂ B]

private theorem constant_smul_map (z : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (z • A).map (algebraMap ℂ B) = z • A.map (algebraMap ℂ B) := by
  ext i j
  change algebraMap ℂ B (z * A i j) = z • algebraMap ℂ B (A i j)
  rw [Algebra.smul_def, map_mul]

/-- Orthogonality in the actual real basis is preservation of the
isotropic form after the specified change of basis. -/
theorem planeIsotropicChange_preserves (A : Matrix (Fin 2) (Fin 2) B)
    (hA : A.transpose * A = 1) :
    let S := planeIsotropicChange.map (algebraMap ℂ B)
    let T := planeIsotropicChangeInverse.map (algebraMap ℂ B)
    let J := planeOrthogonalIsotropicForm.map (algebraMap ℂ B)
    (T * A * S) * J * (T * A * S).transpose = J := by
  let S := planeIsotropicChange.map (algebraMap ℂ B)
  let T := planeIsotropicChangeInverse.map (algebraMap ℂ B)
  let J := planeOrthogonalIsotropicForm.map (algebraMap ℂ B)
  have hTS : T * S = 1 := by
    rw [← Matrix.map_mul, planeIsotropicChange_inverse_mul]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hJ : S * J * S.transpose = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) B) := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M.map (algebraMap ℂ B))
      planeIsotropicChange_form
    simpa only [Matrix.map_mul, Matrix.transpose_map, constant_smul_map,
      Matrix.map_one _ (map_zero _) (map_one _)] using h
  have hAr : A * A.transpose = 1 := mul_eq_one_comm.mp hA
  change (T * A * S) * J * (T * A * S).transpose = J
  calc
    _ = T * A * (S * J * S.transpose) * A.transpose * T.transpose := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (2 : ℂ) • (T * (A * A.transpose) * T.transpose) := by
      rw [hJ]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = (2 : ℂ) • (T * T.transpose) := by rw [hAr, Matrix.mul_one]
    _ = T * (S * J * S.transpose) * T.transpose := by
      rw [hJ]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = (T * S) * J * (T * S).transpose := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = J := by rw [hTS]; simp

end ClassicalFPP.SectionFour.RealPlane
