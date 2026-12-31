import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactDiagonal

/-! The diagonal compact action on a pair of opposite definite subspaces. -/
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

/-- Simultaneous extension of a matrix on both rows by the identity on
the perpendicular complement of their sum. -/
def along (M : Matrix ι ι ℂ) :=
  1 + (P.E * (M-1) * P.Eᵀ + P.T * (M-1) * P.Tᵀ)

@[simp] theorem along_one : P.along 1 = 1 := by simp [along]

theorem alongE (M : Matrix ι ι ℂ) : P.along M * P.E = P.E * M := by
  rw [along,Matrix.add_mul,Matrix.one_mul,Matrix.add_mul,Matrix.mul_assoc _ P.Eᵀ, P.unitE,
    Matrix.mul_assoc _ P.Tᵀ,P.orth',Matrix.mul_one,Matrix.mul_zero,Matrix.mul_sub,
    Matrix.mul_one,add_zero,add_sub_cancel]

theorem alongT (M : Matrix ι ι ℂ) : P.along M * P.T = P.T * M := by
  rw [along,Matrix.add_mul,Matrix.one_mul,Matrix.add_mul,Matrix.mul_assoc _ P.Eᵀ, P.orth,
    Matrix.mul_assoc _ P.Tᵀ,P.unitT,Matrix.mul_zero,Matrix.mul_one,Matrix.mul_sub,
    Matrix.mul_one,zero_add,add_sub_cancel]

@[simp] theorem along_restrict (M : Matrix ι ι ℂ) : P.frame.restrict (P.along M) = M :=
  P.coeff (P.alongE M) (P.alongT M)

theorem along_transpose (M : Matrix ι ι ℂ) : (P.along M)ᵀ = P.along Mᵀ := by
  simp only [along,transpose_add,transpose_mul,transpose_sub,transpose_transpose,transpose_one,
    Matrix.mul_assoc]

theorem along_mul (M N : Matrix ι ι ℂ) : P.along (M * N) = P.along M * P.along N := by
  have h (A : Matrix J ι ℂ) (ha : P.along M * A = A * M) :
      P.along M * (A * (N-1) * Aᵀ) = A * (M * N - M) * Aᵀ := by
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,ha,Matrix.mul_assoc A M,Matrix.mul_sub M,Matrix.mul_one]
  conv_rhs => rhs; unfold along
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_add,h _ (P.alongE M),h _ (P.alongT M)]
  simp only [along,Matrix.mul_sub,Matrix.sub_mul]
  abel

theorem along_orthogonal {M : Matrix ι ι ℂ} (hm : Mᵀ * M = 1) :
    (P.along M)ᵀ * P.along M = 1 := by
  rw [P.along_transpose,←P.along_mul,hm,P.along_one]

theorem along_sign (M : Matrix ι ι ℂ) : Q * P.along M = P.along M * Q := by
  have he : P.Eᵀ * Q = P.sign • P.Eᵀ := by
    simpa only [transpose_mul,P.symm,transpose_smul] using congrArg Matrix.transpose P.qe
  have ht : P.Tᵀ * Q = -(P.sign • P.Tᵀ) := by
    simpa only [transpose_mul,P.symm,transpose_smul,transpose_neg] using congrArg Matrix.transpose P.qt
  simp only [along,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,
    ← Matrix.mul_assoc,P.qe,P.qt,Matrix.neg_mul,Matrix.smul_mul]
  rw [Matrix.mul_assoc _ P.Eᵀ Q,he,Matrix.mul_assoc _ P.Tᵀ Q,ht,Matrix.mul_neg,
    Matrix.mul_smul,Matrix.mul_smul]

#print axioms along_mul
#print axioms along_sign
end PairedFrame
end ClassicalFPP.OrdinaryGrading
