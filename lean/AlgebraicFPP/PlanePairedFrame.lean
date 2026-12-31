import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFrameScalar

/-! The diagonal general linear algebra in the two real rows. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    {Q : Matrix J J ℂ}


/-- The defining bilinear form has opposite signs on the columns of
the two orthonormal frames. Either order of the rows is permitted. -/
structure PairedFrame (Q : Matrix J J ℂ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  E : Matrix J ι ℂ
  T : Matrix J ι ℂ
  unitE : Eᵀ * E = 1
  unitT : Tᵀ * T = 1
  orth : Eᵀ * T = 0
  symm : Qᵀ = Q
  invol : Q * Q = 1
  sign : ℂ
  hs : sign * sign = 1
  qe : Q * E = sign • E
  qt : Q * T = -(sign • T)

namespace PairedFrame
variable (F : PairedFrame Q ι)

theorem orth' : F.Tᵀ * F.E = 0 := by
  simpa only [transpose_mul,transpose_transpose,transpose_zero] using
    congrArg Matrix.transpose F.orth

theorem polar : Q * (F.E + F.T) = F.sign • (F.E - F.T) := by
  rw [Matrix.mul_add,F.qe,F.qt,smul_sub,sub_eq_add_neg]

theorem polar' : (F.E + F.T)ᵀ * Q = F.sign • (F.E - F.T)ᵀ := by
  simpa only [transpose_mul,F.symm,transpose_smul] using congrArg Matrix.transpose F.polar

theorem null : (F.E+F.T)ᵀ * Q * (F.E+F.T) = 0 := by
  rw [Matrix.mul_assoc,F.polar,Matrix.mul_smul,transpose_add,Matrix.add_mul,
    Matrix.mul_sub,Matrix.mul_sub,F.unitE,F.unitT,F.orth,F.orth']
  simp

def frame : HyperbolicFrame Q ι where
  A := F.E + F.T
  B := (1/2:ℂ) • (F.E + F.T)ᵀ
  dual := by
    rw [Matrix.smul_mul,transpose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      F.unitE,F.unitT,F.orth,F.orth']; module
  symm := F.symm
  invol := F.invol
  left := F.null
  right := by
    simp only [transpose_smul,transpose_transpose,Matrix.smul_mul,Matrix.mul_smul,F.null,smul_zero]

theorem formula (X : Matrix ι ι ℂ) : F.frame.gl X = (1/2:ℂ) •
    ((F.E+F.T) * X * (F.E+F.T)ᵀ - (F.E-F.T) * Xᵀ * (F.E-F.T)ᵀ) := by
  have eq : F.frame.direct X = (1/2:ℂ) • ((F.E+F.T) * X * (F.E+F.T)ᵀ) :=
    Matrix.mul_smul _ _ _
  rw [HyperbolicFrame.gl_apply,eq,HyperbolicFrame.contragredient,transpose_smul,
    transpose_mul,transpose_transpose,transpose_mul,Matrix.mul_smul,Matrix.smul_mul,
    ←Matrix.mul_assoc,←Matrix.mul_assoc,F.polar,
    Matrix.mul_assoc _ (F.E+F.T)ᵀ Q,F.polar',Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul F.sign,F.hs,one_smul,smul_sub,←sub_eq_add_neg]

theorem symmetric (X : Matrix ι ι ℂ) (h : Xᵀ = X) :
    F.frame.gl X = F.E * X * F.Tᵀ + F.T * X * F.Eᵀ := by
  rw [F.formula,h]
  simp only [transpose_add,transpose_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub]
  module

theorem skew (X : Matrix ι ι ℂ) (h : Xᵀ = -X) :
    F.frame.gl X = F.E * X * F.Eᵀ + F.T * X * F.Tᵀ := by
  rw [F.formula,h]
  simp only [transpose_add,transpose_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
    Matrix.mul_neg,Matrix.neg_mul]
  module

theorem compact (X : Matrix ι ι ℂ) (h : Xᵀ = -X) :
    (F.frame.gl X)ᵀ = -F.frame.gl X := by
  simp only [F.skew X h,transpose_add,transpose_mul,transpose_transpose,h,
    Matrix.neg_mul,Matrix.mul_neg,←Matrix.mul_assoc,neg_add]

#print axioms symmetric
#print axioms compact
end PairedFrame
end ClassicalFPP.OrdinaryGrading
