import ClassicalFPP.SectionFourScalarCompactLevi
import Mathlib.Tactic.Module

/-! Restriction of the native compact block to a set of symplectic axes. -/

noncomputable section
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFour

/-- The native lower block is the stated linear combination of the
four original symplectic blocks. -/
theorem scalarSymplecticCayley_lower_formula
    {I S : Type*} [Fintype I] [LinearOrder I] [CommRing S] [Algebra ℂ S]
    (M : Matrix (I ⊕ I) (I ⊕ I) S) :
    (scalarSymplecticCayley M).toBlocks₂₂ =
      (1 / 2 : ℂ) • M.toBlocks₁₁ - (Complex.I / 2 : ℂ) • M.toBlocks₂₁ +
        (Complex.I / 2 : ℂ) • M.toBlocks₁₂ + (1 / 2 : ℂ) • M.toBlocks₂₂ := by
  have hR : scalarSymplecticCayleyInverse I S =
      Matrix.fromBlocks ((1 / 2 : ℂ) • (1 : Matrix I I S))
        ((Complex.I / 2 : ℂ) • (1 : Matrix I I S))
        (Complex.I • (1 : Matrix I I S)) 1 := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [scalarSymplecticCayleyInverse, symplecticCayleyInverse,
        Matrix.fromBlocks, Matrix.one_apply, hij, Algebra.smul_def,
        Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Pi.algebraMap_def]
  rw [scalarSymplecticCayley_apply, hR, scalarSymplecticCayleyMatrix_blocks,
    ← Matrix.fromBlocks_toBlocks M]
  simp only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    add_smul, smul_add, smul_smul]
  match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

/-- The native lower block commutes with restriction to any specified
family of symplectic axes. -/
theorem scalarSymplecticCayley_native_submatrix
    {I J S : Type*} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
    [CommRing S] [Algebra ℂ S] (f : J → I)
    (M : Matrix (I ⊕ I) (I ⊕ I) S) :
    (scalarSymplecticCayley (M.submatrix (Sum.map f f) (Sum.map f f))).toBlocks₂₂ =
      (scalarSymplecticCayley M).toBlocks₂₂.submatrix f f := by
  rw [scalarSymplecticCayley_lower_formula, scalarSymplecticCayley_lower_formula]
  ext i j
  rfl

end ClassicalFPP.SectionFour
