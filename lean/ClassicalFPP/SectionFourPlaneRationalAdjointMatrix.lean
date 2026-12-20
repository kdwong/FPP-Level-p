import ClassicalFPP.SectionFourPlaneIsotropicBasis
import ClassicalFPP.SectionFourPlaneRationalPair
import ClassicalFPP.MatrixScalarExtension

/-! The established rational plane adjoint action as conjugation in
the specified isotropic basis. -/

noncomputable section

open Module Matrix TauCeti.Comodule
open scoped Matrix TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The original traceless plane matrix in its positive and negative
isotropic basis. -/
def planeIsotropicLieMatrix : planeLie →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := planeIsotropicChangeInverse * X.val * planeIsotropicChange
  map_add' X Y := by
    change planeIsotropicChangeInverse * (X.val + Y.val) * planeIsotropicChange = _
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' z X := by
    change planeIsotropicChangeInverse * (z • X.val) * planeIsotropicChange = _
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem planeIsotropicLieMatrix_E : planeIsotropicLieMatrix planeE = !![0, 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [planeIsotropicLieMatrix, planeIsotropicChangeInverse, planeIsotropicChange, planeE,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
        ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem planeIsotropicLieMatrix_F : planeIsotropicLieMatrix planeF = !![0, 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [planeIsotropicLieMatrix, planeIsotropicChangeInverse, planeIsotropicChange, planeF,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
        ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem planeIsotropicLieMatrix_H : planeIsotropicLieMatrix planeH = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [planeIsotropicLieMatrix, planeIsotropicChangeInverse, planeIsotropicChange, planeH,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
        ring_nf <;> norm_num [Complex.I_sq] <;> ring

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix

private theorem map_two_by_two {R S : Type*} (f : R → S) (a b c d : R) :
    (!![a, b; c, d]).map f = !![f a, f b; f c, f d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The existing rational adjoint action is universal matrix
conjugation; its inverse matrix is J M-transpose J. -/
theorem planeOrthogonalAdjoint_isotropic_matrix (X : planeLie) :
    matrixScalarExtension planeIsotropicLieMatrix (planeOrthogonalAdjoint.coact X) =
      (M) * (planeIsotropicLieMatrix X).map (algebraMap ℂ O) *
        (planeOrthogonalIsotropicForm.map (algebraMap ℂ O) * (M).transpose *
          planeOrthogonalIsotropicForm.map (algebraMap ℂ O)) := by
  let N := planeOrthogonalIsotropicForm.map (algebraMap ℂ O) * (M).transpose *
    planeOrthogonalIsotropicForm.map (algebraMap ℂ O)
  let c : planeLie →ₗ[ℂ] Matrix (Fin 2) (Fin 2) O :=
    (matrixScalarExtension planeIsotropicLieMatrix).comp
      ((TensorProduct.mk ℂ planeLie O).flip 1)
  have hc (Y : planeLie) : c Y = (planeIsotropicLieMatrix Y).map (algebraMap ℂ O) := by
    change matrixScalarExtension planeIsotropicLieMatrix (Y ⊗ₜ[ℂ] (1 : O)) = _
    rw [matrixScalarExtension_tmul, one_smul]
  let left := (matrixScalarExtension planeIsotropicLieMatrix).comp planeOrthogonalAdjoint.coact
  let right := ((LinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) O)).flip N).comp
    ((LinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) O) (M)).comp c)
  let b := TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans
  have hcol0 := planeOrthogonalGenericMatrix_column_product 0
  have hcol1 := planeOrthogonalGenericMatrix_column_product 1
  have hcol0' : (M) 1 0 * (M) 0 0 = 0 := by rw [mul_comm]; exact hcol0
  have hcol1' : (M) 1 1 * (M) 0 1 = 0 := by rw [mul_comm]; exact hcol1
  have hz : algebraMap ℂ O 0 = 0 := map_zero (algebraMap ℂ O)
  have ho : algebraMap ℂ O 1 = 1 := map_one (algebraMap ℂ O)
  have hn : algebraMap ℂ O (-1) = -1 := by rw [map_neg, ho]
  have hJ : planeOrthogonalIsotropicForm.map (algebraMap ℂ O) =
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) O) := by
    change (!![(0 : ℂ), 1; 1, 0]).map (algebraMap ℂ O) = _
    rw [map_two_by_two, hz, ho]
  have hN : N = !![(M) 1 1, (M) 0 1; (M) 1 0, (M) 0 0] := by
    change planeOrthogonalIsotropicForm.map (algebraMap ℂ O) * (M).transpose *
      planeOrthogonalIsotropicForm.map (algebraMap ℂ O) = _
    rw [hJ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have h : left = right := by
    apply b.ext
    intro i
    fin_cases i
    · change left (b (0 : Fin 3)) = right (b (0 : Fin 3))
      rw [show b (0 : Fin 3) = planeE from TauCeti.basisOfIsSl2Triple_zero plane_sl2 plane_sl2_spans]
      change matrixScalarExtension planeIsotropicLieMatrix (planeOrthogonalAdjoint.coact planeE) =
        (M) * c planeE * N
      rw [hc, planeOrthogonalAdjoint_E, map_add, matrixScalarExtension_tmul,
        matrixScalarExtension_tmul, planeIsotropicLieMatrix_E, planeIsotropicLieMatrix_F,
        map_two_by_two, map_two_by_two, hz, ho, hN]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          pow_two, hcol0, hcol0'] <;> ring
    · change left (b (1 : Fin 3)) = right (b (1 : Fin 3))
      rw [show b (1 : Fin 3) = planeF from TauCeti.basisOfIsSl2Triple_one plane_sl2 plane_sl2_spans]
      change matrixScalarExtension planeIsotropicLieMatrix (planeOrthogonalAdjoint.coact planeF) =
        (M) * c planeF * N
      rw [hc, planeOrthogonalAdjoint_F, map_add, matrixScalarExtension_tmul,
        matrixScalarExtension_tmul, planeIsotropicLieMatrix_E, planeIsotropicLieMatrix_F,
        map_two_by_two, map_two_by_two, hz, ho, hN]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          pow_two, hcol1, hcol1'] <;> ring
    · change left (b (2 : Fin 3)) = right (b (2 : Fin 3))
      rw [show b (2 : Fin 3) = planeH from TauCeti.basisOfIsSl2Triple_two plane_sl2 plane_sl2_spans]
      change matrixScalarExtension planeIsotropicLieMatrix (planeOrthogonalAdjoint.coact planeH) =
        (M) * c planeH * N
      rw [hc, planeOrthogonalAdjoint_H, matrixScalarExtension_tmul, planeIsotropicLieMatrix_H,
        map_two_by_two, hz, ho, hn, hN]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          Matrix.det_fin_two] <;> ring
  have hx := LinearMap.congr_fun h X
  change matrixScalarExtension planeIsotropicLieMatrix (planeOrthogonalAdjoint.coact X) =
    (M) * c X * N at hx
  rw [hc] at hx
  exact hx

end ClassicalFPP.SectionFour.RealPlane
