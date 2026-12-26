import ClassicalFPP.SectionFiveQuaternionicOrdinaryDiagonalMatrix
import ClassicalFPP.SectionFiveQuaternionicCompactDiagonalPoints
import ClassicalFPP.SectionFiveQuaternionicCompactFactorPoints

/-! The two original compact factors of every actual inducing Cartan point. -/

noncomputable section
open Matrix Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "A₁" => quaternionicCompactCoordinateAlgebra (s + m)
local notation "A₂" => quaternionicCompactCoordinateAlgebra s
local notation "f" => (fun (z : Fin s → ℂˣ) (w : Fin m → ℂˣ) ↦
  (quaternionicResidualOrdinaryDiagonalPoint s m z w).comp
    (quaternionicLieCentralizerRestriction (s + m) s H).hom.toAlgHom)

private theorem diagonal_blocks (z : Fin s → ℂˣ) (w : Fin m → ℂˣ) :
    quaternionicCompactBlockCoordinatesRing (Fin (s + m)) (Fin s) ℂ
      (quaternionicOrdinaryDiagonalMatrix s m ℂ z w) =
      Matrix.fromBlocks (symplecticDiagonalMatrix (fun j ↦ Sum.elim z w (finSumFinEquiv.symm j)))
        0 0 (symplecticDiagonalMatrix z) := by
  ext ((i | i) | (j | j)) ((k | k) | (l | l)) <;>
    simp [quaternionicCompactBlockCoordinatesRing, quaternionicOrdinaryDiagonalMatrix,
      quaternionicOrdinaryDiagonalValues, symplecticDiagonalMatrix,
      Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.fromBlocks, Matrix.diagonal_apply]

private theorem factor_matrices (z : Fin s → ℂˣ) (w : Fin m → ℂˣ) :
    (quaternionicCompactLeftPoint (s + m) s (f z w)).val =
        symplecticDiagonalMatrix (fun j ↦ Sum.elim z w (finSumFinEquiv.symm j)) ∧
      (quaternionicCompactRightPoint (s + m) s (f z w)).val = symplecticDiagonalMatrix z := by
  have hb := quaternionicCompactProductMatrix_factor_points (s + m) s (f z w)
  have hm := quaternionicResidualOrdinaryDiagonalPoint_matrix s m z w
  rw [hm, diagonal_blocks] at hb
  constructor
  · exact (congrArg Matrix.toBlocks₁₁ hb).symm
  · exact (congrArg Matrix.toBlocks₂₂ hb).symm

/-- On the original negative compact factor, the actual inducing torus is its full Cartan torus. -/
theorem quaternionicResidualOrdinaryDiagonalPoint_right (z : Fin s → ℂˣ) (w : Fin m → ℂˣ) :
    (f z w).comp (productCoordinateInr A₁ A₂).toAlgHom = quaternionicCompactDiagonalPoint s z := by
  apply quaternionicCompactPoint_eq_diagonal s
  change (quaternionicCompactRightPoint (s + m) s (f z w)).val = _
  exact (factor_matrices s m z w).2

/-- The positive factor has the same line coordinates and the independent residual coordinates. -/
theorem quaternionicResidualOrdinaryDiagonalPoint_left (z : Fin s → ℂˣ) (w : Fin m → ℂˣ) :
    (f z w).comp (productCoordinateInl A₁ A₂).toAlgHom =
      quaternionicCompactDiagonalPoint (s + m) (fun j ↦ Sum.elim z w (finSumFinEquiv.symm j)) := by
  apply quaternionicCompactPoint_eq_diagonal (s + m)
  change (quaternionicCompactLeftPoint (s + m) s (f z w)).val = _
  exact (factor_matrices s m z w).1

end ClassicalFPP.SectionFive
