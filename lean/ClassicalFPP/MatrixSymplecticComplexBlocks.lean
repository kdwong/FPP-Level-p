import ClassicalFPP.SectionFourCentralOrdinaryCompactFactorBlocks

/-! Equality of the diagonal halves of a real matrix commuting with the
standard symplectic complex structure. -/

noncomputable section

open Matrix

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- A matrix commuting with the standard symplectic complex structure
has equal upper-left and lower-right blocks. -/
theorem diagonal_blocks_eq_of_commute_J
    (X : Matrix (I ⊕ I) (I ⊕ I) R)
    (hX : Commute X (Matrix.J I R)) : X.toBlocks₁₁ = X.toBlocks₂₂ := by
  have h := congrArg Matrix.toBlocks₁₂ hX.eq
  conv at h => lhs; rw [← Matrix.fromBlocks_toBlocks X]
  conv at h => rhs; rw [← Matrix.fromBlocks_toBlocks X]
  simp only [Matrix.J, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₁₂, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.mul_neg, neg_one_mul, zero_add, add_zero] at h
  exact neg_injective h

end ClassicalFPP.SectionFour
