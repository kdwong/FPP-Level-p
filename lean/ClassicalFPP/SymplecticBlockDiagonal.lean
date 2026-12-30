import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.SymplecticGroup

/-! General-linear blocks of block-diagonal symplectic matrices. -/

noncomputable section

open Matrix

namespace ClassicalFPP

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
  (M : Matrix (I ⊕ I) (I ⊕ I) R) (hM : M ∈ Matrix.symplecticGroup I R)
  (hdiag : M = Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂)

include hM hdiag

/-- The upper block of a block-diagonal symplectic matrix is invertible. -/
theorem symplectic_block_upper_isUnit : IsUnit M.toBlocks₁₁ := by
  have hU : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det _).2 (SymplecticGroup.symplectic_det hM)
  rw [hdiag] at hU
  exact (Matrix.isUnit_fromBlocks_zero₂₁.mp hU).1

/-- The lower block of a block-diagonal symplectic matrix is its upper inverse transpose. -/
theorem symplectic_block_lower_eq_inverse_transpose :
    M.toBlocks₂₂ = (M.toBlocks₁₁⁻¹).transpose := by
  have hform := SymplecticGroup.mem_iff.mp hM
  change M * Matrix.J I R * M.transpose = Matrix.J I R at hform
  rw [hdiag] at hform
  have hAD := congrArg (fun X ↦ X.toBlocks₁₂) hform
  simp only [Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose,
    Matrix.toBlocks_fromBlocks₁₂, Matrix.transpose_zero, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, add_zero, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, neg_inj] at hAD
  have hD : M.toBlocks₁₁⁻¹ = M.toBlocks₂₂.transpose := Matrix.inv_eq_right_inv hAD
  exact (Matrix.transpose_transpose M.toBlocks₂₂).symm.trans
    (congrArg Matrix.transpose hD.symm)

end ClassicalFPP
