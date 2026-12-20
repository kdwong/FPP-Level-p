import ClassicalFPP.SectionFourPlaneRationalAdjointMatrix
import ClassicalFPP.SectionFourPlaneTracelessScalarExtension

/-! Trace and triangularity determine the positive plane root line. -/

noncomputable section

open Matrix
open scoped Matrix TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

theorem planeIsotropicLieMatrix_injective : Function.Injective planeIsotropicLieMatrix := by
  intro X Y h
  apply Subtype.ext
  have hST : planeIsotropicChange * planeIsotropicChangeInverse = 1 :=
    mul_eq_one_comm.mp planeIsotropicChange_inverse_mul
  have he := congrArg (fun Z : Matrix (Fin 2) (Fin 2) ℂ ↦
    planeIsotropicChange * Z * planeIsotropicChangeInverse) h
  change planeIsotropicChange * (planeIsotropicChangeInverse * X.val * planeIsotropicChange) *
      planeIsotropicChangeInverse =
    planeIsotropicChange * (planeIsotropicChangeInverse * Y.val * planeIsotropicChange) *
      planeIsotropicChangeInverse at he
  simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc planeIsotropicChange
    planeIsotropicChangeInverse, hST, Matrix.one_mul, Matrix.mul_one] using he

theorem planeCartanTrace_eq_isotropic_diagonal (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (planeH.val * X) =
      2 * planeIsotropicLieMatrix (planeTracelessProjection X) 0 0 := by
  norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, planeH, planeTracelessProjection, planeIsotropicLieMatrix,
    planeIsotropicChangeInverse, planeIsotropicChange]
  <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

/-- Zero scalar trace, zero Cartan trace, and the actual upper
triangular condition characterize the prescribed positive root line. -/
theorem plane_eq_positiveRoot_of_trace_upper (X : Matrix (Fin 2) (Fin 2) ℂ)
    (htrace : Matrix.trace X = 0) (hCartan : Matrix.trace (planeH.val * X) = 0)
    (hupper : planeIsotropicLieMatrix (planeTracelessProjection X) 1 0 = 0) :
    X = planeIsotropicLieMatrix (planeTracelessProjection X) 0 1 • planeE.val := by
  let Y := planeTracelessProjection X
  let c := planeIsotropicLieMatrix Y 0 1
  have hY : Y.val = X := by
    change (planeTracelessProjection X).val = X
    rw [← planeTracelessMatrix_complex, planeTracelessMatrix_trace_formula, htrace]
    simp
  have hd : planeIsotropicLieMatrix Y 0 0 = 0 := by
    have h := planeCartanTrace_eq_isotropic_diagonal X
    rw [hCartan] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
  have hsum : planeIsotropicLieMatrix Y 0 0 + planeIsotropicLieMatrix Y 1 1 = 0 := by
    rw [← Matrix.trace_fin_two]
    change Matrix.trace (planeIsotropicChangeInverse * Y.val * planeIsotropicChange) = 0
    have hST := mul_eq_one_comm.mp planeIsotropicChange_inverse_mul
    rw [Matrix.trace_mul_cycle, hST, Matrix.one_mul]
    exact Y.property
  have hd' : planeIsotropicLieMatrix Y 1 1 = 0 := by linear_combination hsum - hd
  have he : Y = c • planeE := by
    apply planeIsotropicLieMatrix_injective
    rw [map_smul, planeIsotropicLieMatrix_E]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using hd
    · simp [c]
    · simpa using hupper
    · simpa using hd'
  have h := congrArg Subtype.val he
  rw [hY] at h
  exact h

end ClassicalFPP.SectionFour.RealPlane
