import ClassicalFPP.MatrixFiberBlockDiagonal
import ClassicalFPP.SplitAxisMultiplicities

/-! The positive half of the full compact ordinary-Levi matrix is the
block diagonal matrix on the actual split-axis fibers. -/

noncomputable section

open Matrix
open scoped Classical

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

/-- The actual positive compact ordinary-Levi matrix is block diagonal
after reindexing by the split-axis fibers. The fibers have dimensions
two and one according to `centralSplitAxis_fiber_card`. -/
theorem centralOriginalOrdinaryCompact_positive_factor_blocks :
    let O := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
    let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
      (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
    let Cinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
    let X := (Cinv * centralOriginalOrdinaryGenericMatrix s hs * C).toBlocks₁₁
    let e := (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)).symm
    Matrix.reindex e e X =
      Matrix.blockDiagonal' (Matrix.blockDiag' (Matrix.reindex e e X)) := by
  let O := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
  let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
  let Cinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
  let X := (Cinv * centralOriginalOrdinaryGenericMatrix s hs * C).toBlocks₁₁
  have hX : ∀ i j, centralSplitAxis s hs i ≠ centralSplitAxis s hs j → X i j = 0 := by
    intro i j hij
    change (Cinv * centralOriginalOrdinaryGenericMatrix s hs * C) (.inl i) (.inl j) = 0
    exact centralOriginalOrdinaryCompact_axis_block_support s hs (.inl i) (.inl j) hij
  exact matrix_reindex_eq_blockDiagonal_of_fiber_support (centralSplitAxis s hs) X hX

end ClassicalFPP.SectionFour
