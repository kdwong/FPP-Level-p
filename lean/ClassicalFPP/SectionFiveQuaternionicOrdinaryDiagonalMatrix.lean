import ClassicalFPP.SectionFiveQuaternionicOrdinarySymplecticAction

/-! The original compact diagonal represented by each inducing torus point. -/

noncomputable section
open Matrix Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ) (R : Type*) [CommRing R]

/-- The original positive-half compact diagonal: the line and residual
coordinates in the first factor, and the same line coordinates in the second. -/
def quaternionicOrdinaryDiagonalValues (z : Fin s → Rˣ) (w : Fin m → Rˣ) :
    Fin (s + m) ⊕ Fin s → Rˣ :=
  Sum.elim (fun j ↦ Sum.elim z w (finSumFinEquiv.symm j)) z

/-- The full symplectic defining diagonal in the original signature order. -/
def quaternionicOrdinaryDiagonalMatrix (z : Fin s → Rˣ) (w : Fin m → Rˣ) :=
  Matrix.diagonal (Sum.elim
    (fun j ↦ (quaternionicOrdinaryDiagonalValues s m R z w j : R))
    (fun j ↦ ((quaternionicOrdinaryDiagonalValues s m R z w j)⁻¹ : Rˣ).val))

private theorem line_product_diagonal (z : Fin s → Rˣ) :
    (symplecticLineProduct (Fin s) R
      (fun i ↦ ⟨symplecticDiagonalMatrix (fun _ : Fin 1 ↦ z i), symplecticDiagonalMatrix_mem _⟩)).val =
      symplecticDiagonalMatrix z := by
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    simp [symplecticLineProduct, symplecticLineProductMatrix, Matrix.coe_reindexRingEquiv,
      Matrix.reindex_apply, symplecticLineIndices, Matrix.blockDiagonal_apply,
      symplecticDiagonalMatrix, Matrix.diagonal_apply, hij]

/-- The prescribed negative conjugation fixes every diagonal line matrix. -/
private theorem sign_conjugation_diagonal (z : Fin s → Rˣ) :
    symplecticSignMatrix (Fin s) R * symplecticDiagonalMatrix z *
      symplecticSignMatrix (Fin s) R = symplecticDiagonalMatrix z := by
  rw [symplecticDiagonalMatrix, ← Matrix.fromBlocks_diagonal]
  simp only [symplecticSignMatrix, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, neg_zero]

theorem quaternionicOrdinaryCompactProductMatrix_diagonal
    (z : Fin s → Rˣ) (w : Fin m → Rˣ) :
    quaternionicOrdinaryCompactProductMatrix s m R
      (fun i ↦ ⟨symplecticDiagonalMatrix (fun _ : Fin 1 ↦ z i), symplecticDiagonalMatrix_mem _⟩,
        ⟨symplecticDiagonalMatrix w, symplecticDiagonalMatrix_mem _⟩) =
      quaternionicOrdinaryDiagonalMatrix s m R z w := by
  apply (quaternionicOrdinarySplitMatrixCoordinates s m R).injective
  rw [quaternionicOrdinaryCompactProductMatrix_coordinates, line_product_diagonal]
  rw [pairedCompactBlock, sign_conjugation_diagonal]
  change Matrix.fromBlocks (Matrix.fromBlocks _ 0 0 _) 0 0 _ =
    (Matrix.diagonal _).submatrix (quaternionicOrdinarySplitIndices s m).symm
      (quaternionicOrdinarySplitIndices s m).symm
  rw [Matrix.submatrix_diagonal_equiv]
  ext (((i | i) | (a | a)) | (i | i)) (((j | j) | (b | b)) | (j | j)) <;>
    simp [quaternionicOrdinaryDiagonalMatrix, quaternionicOrdinaryDiagonalValues,
      quaternionicOrdinarySplitIndices, symplecticDiagonalMatrix, Matrix.fromBlocks,
      Matrix.diagonal_apply]

/-- Evaluation of the ORIGINAL compact defining matrix at an actual
inducing torus point is its exact original compact Cartan diagonal. -/
theorem quaternionicResidualOrdinaryDiagonalPoint_matrix
    (z : Fin s → ℂˣ) (w : Fin m → ℂˣ) :
    let d := quaternionicResidualRegularParameters s
    let H := (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
    (quaternionicCompactProductMatrix (s + m) s).map
      ((quaternionicResidualOrdinaryDiagonalPoint s m z w).comp
        (quaternionicLieCentralizerRestriction (s + m) s H).hom.toAlgHom) =
      quaternionicOrdinaryDiagonalMatrix s m ℂ z w :=
  (quaternionicOrdinaryCompactProductEval_matrix s m (quaternionicResidualRegularParameters s) _).trans
    (quaternionicOrdinaryCompactProductMatrix_diagonal s m ℂ z w)

end ClassicalFPP.SectionFive
