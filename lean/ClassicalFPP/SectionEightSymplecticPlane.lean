import ClassicalFPP.SectionEightInvariantAreas
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The adjoint on a symplectic plane. -/
noncomputable section
open Matrix
open scoped Classical Matrix
namespace ClassicalFPP.SectionEight.Active
open Areas
local notation "J" => Areas.J
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem J_transpose : Jᵀ = -J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Areas.J]

theorem J_square : J * J = -(1 : Plane) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Areas.J,Matrix.mul_apply,Fin.sum_univ_two]

/-- The adjoint of a two-by-two matrix with respect to the area form. -/
def planeAdjoint (X : Plane) : Plane := -(J * Xᵀ * J)

theorem planeAdjoint_eq (X : Plane) :
    planeAdjoint X = !![X 1 1,-X 0 1;-X 1 0,X 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [planeAdjoint,Matrix.neg_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply] <;>
    simp [Areas.J]

theorem planeAdjoint_twice (X : Plane) : planeAdjoint (planeAdjoint X) = X := by
  rw [planeAdjoint_eq,planeAdjoint_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem planeAdjoint_product (X : Plane) : planeAdjoint X * X = X.det • (1 : Plane) := by
  rw [planeAdjoint,Matrix.neg_mul,Matrix.mul_assoc J Xᵀ,Matrix.mul_assoc J (Xᵀ * J) X,area_change,
    Matrix.mul_smul,J_square,smul_neg,neg_neg]

theorem product_planeAdjoint (X : Plane) : X * planeAdjoint X = X.det • (1 : Plane) := by
  rw [planeAdjoint,Matrix.mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc]
  have h := area_change Xᵀ
  rw [transpose_transpose,det_transpose] at h
  rw [h,Matrix.smul_mul,J_square,smul_neg,neg_neg]

theorem planeAdjoint_trace (X Y : Plane) :
    (planeAdjoint X * planeAdjoint Y).trace = (X * Y).trace := by
  simp only [planeAdjoint_eq,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,
    Matrix.mul_apply]
  simp
  ring

theorem planeAdjoint_scalar (X : Plane) (h : planeAdjoint X = X) :
    X = (X.trace / 2) • (1 : Plane) := by
  rw [planeAdjoint_eq] at h
  have he (i j : Fin 2) := congrFun (congrFun h i) j
  have ha : X 1 1 = X 0 0 := he 0 0
  have hb : -(X 0 1) = X 0 1 := he 0 1
  have hc : -(X 1 0) = X 1 0 := he 1 0
  have hb' : X 0 1 = 0 := by linear_combination -hb / 2
  have hc' : X 1 0 = 0 := by linear_combination -hc / 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace,Fin.sum_univ_two,ha,hb',hc'] <;> ring

end ClassicalFPP.SectionEight.Active
