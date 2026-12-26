import ClassicalFPP.SectionFiveQuaternionicCompactDiagonalWeights
import ClassicalFPP.SectionFiveQuaternionicCompactLeviEvaluation

/-! The rational Cartan torus has exactly the original symplectic diagonal points. -/

noncomputable section
open Matrix Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (r : ℕ)

private theorem universal_diagonal_evaluation (z : Fin r → ℂˣ) :
    (symplecticUniversalDiagonal ℂ r).map (SectionFour.diagonalLaurentEvaluation r z) =
      symplecticDiagonalMatrix z := by
  rw [symplecticUniversalDiagonal, Matrix.diagonal_map (f := SectionFour.diagonalLaurentEvaluation r z)
    (map_zero _), symplecticDiagonalMatrix]
  congr 1
  funext k
  rcases k with j | j
  · change SectionFour.diagonalLaurentEvaluation r z (diagonalLaurentMonomial (Pi.single j 1)) = _
    rw [SectionFour.diagonalLaurentEvaluation_monomial, Finset.prod_eq_single j]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · simp
  · change SectionFour.diagonalLaurentEvaluation r z (diagonalLaurentMonomial (-Pi.single j 1)) = _
    rw [SectionFour.diagonalLaurentEvaluation_monomial, Finset.prod_eq_single j]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · simp

theorem quaternionicCompactDiagonalPoint_matrix (z : Fin r → ℂˣ) :
    toSymplecticBlocks r ℂ ((quaternionicCompactUniversal r).val.map
      (quaternionicCompactDiagonalPoint r z)) = symplecticDiagonalMatrix z := by
  change (toSymplecticBlocks r (DiagonalLaurentCoordinate (Fin r))
    ((quaternionicCompactUniversal r).val.map (quaternionicCompactDiagonalCoordinate r))).map
      (SectionFour.diagonalLaurentEvaluation r z) = _
  rw [quaternionicCompactDiagonalCoordinate_matrix]
  exact universal_diagonal_evaluation r z

/-- The torus point is evaluation at the corresponding original symplectic matrix. -/
theorem quaternionicCompactDiagonalPoint_eq_eval (z : Fin r → ℂˣ) :
    quaternionicCompactDiagonalPoint r z = quaternionicCompactComplexEval r
      ⟨symplecticDiagonalMatrix z, symplecticDiagonalMatrix_mem z⟩ := by
  apply quaternionicCompactUpperCoordinate_ext r
  apply (toSymplecticBlocks r ℂ).injective
  rw [quaternionicCompactDiagonalPoint_matrix, quaternionicCompactComplexEval_matrix]

/-- The original defining matrix determines the point of the compact Cartan torus. -/
theorem quaternionicCompactPoint_eq_diagonal
    (p : (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r) →ₐ[ℂ] ℂ) (z : Fin r → ℂˣ)
    (hp : toSymplecticBlocks r ℂ ((quaternionicCompactUniversal r).val.map p) =
      symplecticDiagonalMatrix z) : p = quaternionicCompactDiagonalPoint r z := by
  apply quaternionicCompactUpperCoordinate_ext r
  apply (toSymplecticBlocks r ℂ).injective
  exact hp.trans (quaternionicCompactDiagonalPoint_matrix r z).symm

end ClassicalFPP.SectionFive
