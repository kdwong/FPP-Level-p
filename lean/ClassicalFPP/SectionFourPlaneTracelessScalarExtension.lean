import ClassicalFPP.SectionFourPlaneLevi
import ClassicalFPP.MatrixScalarExtensionNaturality

/-! The traceless plane projection over an arbitrary complex algebra. -/

noncomputable section

open Matrix
open scoped Matrix TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B : Type*} [CommRing B] [Algebra ℂ B]

/-- The traceless part, with the scalar one-half taken in ℂ. -/
def planeTracelessMatrix : Matrix (Fin 2) (Fin 2) B →ₗ[B] Matrix (Fin 2) (Fin 2) B where
  toFun X := !![algebraMap ℂ B (1 / 2) * (X 0 0 - X 1 1), X 0 1;
    X 1 0, algebraMap ℂ B (1 / 2) * (X 1 1 - X 0 0)]
  map_add' X Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' z X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [smul_eq_mul] <;> ring

theorem planeTracelessMatrix_trace_formula (X : Matrix (Fin 2) (Fin 2) B) :
    planeTracelessMatrix X =
      X - algebraMap ℂ B (1 / 2) • (Matrix.trace X • (1 : Matrix (Fin 2) (Fin 2) B)) := by
  have hh : algebraMap ℂ B (1 / 2) + algebraMap ℂ B (1 / 2) = 1 := by
    rw [← map_add]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j
  · change algebraMap ℂ B (1 / 2) * (X 0 0 - X 1 1) =
      X 0 0 - algebraMap ℂ B (1 / 2) * (Matrix.trace X * 1)
    rw [Matrix.trace_fin_two]
    linear_combination X 0 0 * hh
  · change X 0 1 = X 0 1 - algebraMap ℂ B (1 / 2) * (Matrix.trace X * 0)
    ring
  · change X 1 0 = X 1 0 - algebraMap ℂ B (1 / 2) * (Matrix.trace X * 0)
    ring
  · change algebraMap ℂ B (1 / 2) * (X 1 1 - X 0 0) =
      X 1 1 - algebraMap ℂ B (1 / 2) * (Matrix.trace X * 1)
    rw [Matrix.trace_fin_two]
    linear_combination X 1 1 * hh

theorem planeTracelessMatrix_complex (X : Matrix (Fin 2) (Fin 2) ℂ) :
    planeTracelessMatrix X = (planeTracelessProjection X).val := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeTracelessMatrix, planeTracelessProjection, Matrix.trace,
      Matrix.diag, Fin.sum_univ_two] <;> ring

/-- Taking the traceless part commutes with conjugation by an
orthogonal matrix over every complex coefficient algebra. -/
theorem planeTracelessMatrix_conjugation
    (A X : Matrix (Fin 2) (Fin 2) B) (hA : A.transpose * A = 1) :
    planeTracelessMatrix (A * X * A.transpose) = A * planeTracelessMatrix X * A.transpose := by
  have hAr : A * A.transpose = 1 := mul_eq_one_comm.mp hA
  have ht : Matrix.trace (A * X * A.transpose) = Matrix.trace X := by
    rw [Matrix.trace_mul_cycle, hA, Matrix.one_mul]
  rw [planeTracelessMatrix_trace_formula, planeTracelessMatrix_trace_formula]
  rw [ht, Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hAr]

theorem planeTracelessMatrix_scalarExtension
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (t : V ⊗[ℂ] B) :
    matrixScalarExtension
        ((LieSubalgebra.incl planeLie).toLinearMap.comp
          (planeTracelessProjection.toLinearMap.comp f)) t =
      planeTracelessMatrix (matrixScalarExtension f t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [map_add, ht, hu]
  | tmul v b =>
      rw [matrixScalarExtension_tmul, matrixScalarExtension_tmul, map_smul]
      congr 1
      change ((planeTracelessProjection (f v)).val).map (algebraMap ℂ B) =
        planeTracelessMatrix ((f v).map (algebraMap ℂ B))
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [planeTracelessMatrix, planeTracelessProjection, Matrix.trace,
          Matrix.diag, Fin.sum_univ_two, map_sub, div_eq_mul_inv, map_mul] <;> ring

end ClassicalFPP.SectionFour.RealPlane
