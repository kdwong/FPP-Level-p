import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixCompactDiagonals

/-! The compact Cartan matrix in a real frame. -/
noncomputable section
open Matrix Complex Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SectionSix

variable (E : Type) [Fintype E] [DecidableEq E]
    {J : Type} [Fintype J] [DecidableEq J]

def realRowMatrix (x : J → ℂ) : Matrix (CompactRowIndex E J) (CompactRowIndex E J) ℂ :=
  fromBlocks 0 0 0 (fromBlocks 0 ((-I) • diagonal x) (I • diagonal x) 0)

theorem real_pair_matrix (x : J → ℂ) :
    fromBlocks 0 ((-I) • diagonal x) (I • diagonal x) 0 * compactPairBasis J =
    compactPairBasis J * diagonal (Sum.elim x (fun i ↦ -x i)) := by
  have hd : diagonal (Sum.elim x (fun i ↦ -x i)) =
      fromBlocks (diagonal x) 0 0 (-diagonal x) := by
    ext i j
    cases i <;> cases j <;> simp [fromBlocks,diagonal_apply]
  rw [hd]
  simp only [compactPairBasis,fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,
    mul_neg,smul_smul,smul_neg,neg_smul,← mul_div_assoc,mul_neg,I_mul_I,neg_one_smul,neg_neg]
  ext i j
  cases i <;> cases j <;> simp [fromBlocks,smul_eq_mul] <;> ring_nf <;> norm_num [I_sq]

theorem real_row_matrix (x : J → ℂ) :
    realRowMatrix E x * compactRowBasis E J =
    compactRowBasis E J * diagonal (compactRowCartanWeight x) := by
  have hd : diagonal (compactRowCartanWeight (E := E) x) =
      fromBlocks 0 0 0 (diagonal (Sum.elim x (fun i ↦ -x i))) := by
    ext i j
    cases i <;> cases j <;> simp [compactRowCartanWeight,fromBlocks,diagonal_apply]
  rw [hd]
  simp only [realRowMatrix,compactRowBasis,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,smul_zero,add_zero,zero_add,real_pair_matrix]

variable (F : Type) [Fintype F] [DecidableEq F]
    {K : Type} [Fintype K] [DecidableEq K]

theorem real_rows_matrix (x : J ⊕ K → ℂ) :
    fromBlocks (realRowMatrix E (fun i ↦ x (.inl i))) 0 0
        (realRowMatrix F (fun i ↦ x (.inr i))) * orthogonalCompactBasis E J F K =
    orthogonalCompactBasis E J F K * diagonal (signatureCartanDiagonalCoordinate x) := by
  have hd : diagonal (@signatureCartanDiagonalCoordinate E J F K x) =
      fromBlocks (diagonal (compactRowCartanWeight (E := E) (fun i ↦ x (.inl i)))) 0 0
        (diagonal (compactRowCartanWeight (E := F) (fun i ↦ x (.inr i)))) := by
    ext i j
    cases i <;> cases j <;>
      simp [signatureCartanDiagonalCoordinate,signatureCartanWeight,fromBlocks,diagonal_apply]
  rw [hd]
  simp only [orthogonalCompactBasis,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,smul_zero,add_zero,zero_add,
    Matrix.smul_mul,Matrix.mul_smul,real_row_matrix]

#print axioms real_rows_matrix
end ClassicalFPP.SectionSix
