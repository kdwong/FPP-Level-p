import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.Classical

noncomputable section
open Matrix LieAlgebra

namespace ClassicalFPP

/-- The two diagonal entries corresponding to a symplectic coordinate pair sum to zero. -/
theorem symplectic_diagonal_pair {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (A : LieAlgebra.Symplectic.sp I R) (j : I) :
    A.val (.inl j) (.inl j) + A.val (.inr j) (.inr j) = 0 := by
  have h : (Matrix.J I R).IsSkewAdjoint A.val := by
    simpa only [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule] using A.property
  change A.val.transpose * Matrix.J I R = Matrix.J I R * (-A.val) at h
  apply add_eq_zero_iff_eq_neg.mpr
  apply neg_eq_iff_eq_neg.mp
  simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.J, Matrix.fromBlocks,
    Matrix.one_apply, Matrix.transpose_apply] using
    congrArg (fun C : Matrix (I ⊕ I) (I ⊕ I) R ↦ C (.inl j) (.inr j)) h

end ClassicalFPP
