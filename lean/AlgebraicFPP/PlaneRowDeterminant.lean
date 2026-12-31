import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDiagonalLift
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Determinants on the two definite summands of a mixed orthogonal space. -/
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

namespace PairedFrame
variable (P : PairedFrame Q ι)


/-- Determinant on the range of an idempotent, extended by the identity
on the complementary summand. -/
def rowDet (S X : Matrix J J ℂ) : ℂ := det (1 + S * (X - 1))

theorem rowDet_one (S : Matrix J J ℂ) : rowDet S 1 = 1 := by simp [rowDet]

theorem rowDet_mul {S X : Matrix J J ℂ} (hs : S * S = S) (hx : S * X = X * S)
    (Y : Matrix J J ℂ) : rowDet S (X * Y) = rowDet S X * rowDet S Y := by
  rw [rowDet,rowDet,rowDet,← det_mul]
  congr 1
  have h : S * (X - 1) * S = S * (X - 1) := by
    rw [Matrix.mul_assoc,Matrix.sub_mul,←hx,Matrix.one_mul,Matrix.mul_sub,
      ← Matrix.mul_assoc,hs,Matrix.mul_sub,Matrix.mul_one]
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc _ S,h,
    Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub X,Matrix.mul_one]
  simp only [Matrix.mul_sub,Matrix.mul_one]
  abel

theorem rowDet_orthogonal {S X : Matrix J J ℂ} (hs : S * S = S) (hs' : Sᵀ = S)
    (hx : S * X = X * S) (ho : Xᵀ * X = 1) :
    rowDet S X * rowDet S X = 1 := by
  have h' : rowDet S Xᵀ = rowDet S X := by
    rw [rowDet,rowDet,←det_transpose (1+S*(Xᵀ-1)),transpose_add,transpose_one,
      transpose_mul,transpose_sub,transpose_transpose,transpose_one,hs',Matrix.sub_mul,
      Matrix.one_mul,←hx,Matrix.mul_sub,Matrix.mul_one]
  have he := rowDet_mul hs hx Xᵀ
  rw [mul_eq_one_comm.mp ho,rowDet_one,h'] at he
  exact he.symm

def cut : Matrix J J ℂ := (1/2:ℂ) • (1 + P.sign • Q)

theorem cut_symm : P.cutᵀ = P.cut := by simp only [cut,transpose_smul,transpose_add,P.symm,transpose_one]

theorem cut_mul : P.cut * P.cut = P.cut := by
  rw [cut,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
    Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,P.invol,smul_smul P.sign,P.hs,one_smul]
  module

theorem cut_comm {X : Matrix J J ℂ} (hq : Q * X = X * Q) : P.cut * X = X * P.cut := by
  rw [cut,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,
    Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,hq]

theorem cut_E : P.cut * P.E = P.E := by
  rw [cut,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,P.qe,
    smul_smul,P.hs,one_smul]
  module

theorem cut_T : P.cut * P.T = 0 := by
  rw [cut,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,P.qt,smul_neg,
    smul_smul,P.hs,one_smul,add_neg_cancel,smul_zero]

theorem cut_det (M : Matrix ι ι ℂ) : rowDet P.cut (P.along M) = det M := by
  rw [rowDet,along,add_sub_cancel_left,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    P.cut_E,← Matrix.mul_assoc,← Matrix.mul_assoc,P.cut_T,Matrix.zero_mul,
    Matrix.zero_mul,add_zero,det_one_add_mul_comm,← Matrix.mul_assoc,P.unitE,Matrix.one_mul,
    add_sub_cancel]

theorem other_det (M : Matrix ι ι ℂ) : rowDet (1-P.cut) (P.along M) = det M := by
  have he : (1-P.cut) * P.E = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,P.cut_E,sub_self]
  have ht : (1-P.cut) * P.T = P.T := by rw [Matrix.sub_mul,Matrix.one_mul,P.cut_T,sub_zero]
  rw [rowDet,along,add_sub_cancel_left,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    he,← Matrix.mul_assoc,← Matrix.mul_assoc,ht,Matrix.zero_mul,
    Matrix.zero_mul,zero_add,det_one_add_mul_comm,← Matrix.mul_assoc,P.unitT,Matrix.one_mul,
    add_sub_cancel]

#print axioms cut_det
#print axioms other_det
end PairedFrame
end ClassicalFPP.OrdinaryGrading
