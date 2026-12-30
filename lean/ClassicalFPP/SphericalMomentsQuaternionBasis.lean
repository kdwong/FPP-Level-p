import ClassicalFPP.SphericalMomentsLowerTrace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open Matrix
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The four quaternionic units in the complex two-dimensional representation. -/
def quaternionUnit : Fin 4 → Mat :=
  ![!![1, 0; 0, 1], !![Complex.I, 0; 0, -Complex.I],
    !![0, 1; -1, 0], !![0, Complex.I; Complex.I, 0]]

theorem quaternionUnit_det (i : Fin 4) : (quaternionUnit i).det = 1 := by
  fin_cases i <;> norm_num [quaternionUnit,Matrix.det_fin_two,Complex.I_mul_I]

theorem quaternionUnit_right (i : Fin 4) :
    quaternionUnit i * (quaternionUnit i).adjugate = 1 := by
  rw [Matrix.mul_adjugate,quaternionUnit_det,one_smul]

theorem quaternionUnit_left (i : Fin 4) :
    (quaternionUnit i).adjugate * quaternionUnit i = 1 := by
  rw [Matrix.adjugate_mul,quaternionUnit_det,one_smul]

/-- The symplectic transpose is self-adjoint for the trace pairing. -/
theorem trace_adjugate_two (A E : Mat) :
    Matrix.trace (A * E.adjugate) = Matrix.trace (E * A.adjugate) := by
  simp [Matrix.trace_fin_two,Matrix.mul_apply,Matrix.adjugate_fin_two,Fin.sum_univ_two]
  <;> ring

/-- The quaternionic units and their symplectic transposes are dual
for the normalized trace. -/
theorem quaternionUnit_lower (A : Mat) :
    ∑ i, (Matrix.trace (quaternionUnit i * A) / (Fintype.card (Fin 2) : ℂ)) •
      (quaternionUnit i).adjugate = A := by
  rw [Fin.sum_univ_four, show quaternionUnit 0 = !![1,0;0,1] from rfl,
    show quaternionUnit 1 = !![Complex.I,0;0,-Complex.I] from rfl,
    show quaternionUnit 2 = !![0,1;-1,0] from rfl,
    show quaternionUnit 3 = !![0,Complex.I;Complex.I,0] from rfl]
  simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem quaternionUnit_upper (A : Mat) :
    ∑ i, (Matrix.trace (A * (quaternionUnit i).adjugate) / (Fintype.card (Fin 2) : ℂ)) •
      quaternionUnit i = A := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (quaternionUnit_lower A)
  have h : (quaternionUnit i).adjugate = quaternionUnit i ∨
      (quaternionUnit i).adjugate = -quaternionUnit i := by
    fin_cases i
    · left; ext i j; fin_cases i <;> fin_cases j <;>
        simp [quaternionUnit,Matrix.adjugate_fin_two]
    all_goals
      right; ext i j; fin_cases i <;> fin_cases j <;>
        simp [quaternionUnit,Matrix.adjugate_fin_two]
  rw [Matrix.trace_mul_comm]
  rcases h with h | h
  · rw [h]
  · rw [h,Matrix.neg_mul,Matrix.trace_neg,neg_div,neg_smul,smul_neg]

end ClassicalFPP.SphericalMoments
