import ClassicalFPP.SymplecticLineProductWeights
import ClassicalFPP.MatrixDiagonalCentralizerSupport

/-! Support of the full paired split centralizer over every real algebra. -/

noncomputable section
open Matrix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

namespace ClassicalFPP

variable {I Z R : Type*} [Fintype I] [DecidableEq I]
  [Fintype Z] [DecidableEq Z] [CommRing R]

/-- Squared split weights on the positive line, residual, and negative line spaces. -/
def pairedSymplecticSplitSquareWeights (d : I → R) : ((I ⊕ I) ⊕ Z) ⊕ (I ⊕ I) → R :=
  Sum.elim (Sum.elim (Sum.elim (fun i ↦ d i ^ 2) (fun i ↦ d i ^ 2)) (fun _ ↦ 0))
    (Sum.elim (fun i ↦ d i ^ 2) (fun i ↦ d i ^ 2))

theorem pairedSymplecticSplit_square (d : I → R) :
    pairedWeightedSplitBlock (Z := Z) (symplecticLineWeightMatrix d) (symplecticSignMatrix I R) *
      pairedWeightedSplitBlock (Z := Z) (symplecticLineWeightMatrix d) (symplecticSignMatrix I R) =
      Matrix.diagonal (pairedSymplecticSplitSquareWeights (Z := Z) d) := by
  let W := symplecticLineWeightMatrix d
  let D := symplecticSignMatrix I R
  have hd : D * D = 1 := symplecticSignMatrix_square I R
  have hc : D * W = W * D := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [D, W, symplecticSignMatrix, symplecticLineWeightMatrix,
        Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.fromBlocks, hij]
  have hleft : (W * D) * (D * W) = W * W := by
    calc
      _ = W * (D * D) * W := by noncomm_ring
      _ = _ := by rw [hd, Matrix.mul_one]
  have hright : (D * W) * (W * D) = W * W :=
    (congrArg₂ (· * ·) hc hc.symm).trans hleft
  have hw : W * W = Matrix.diagonal (Sum.elim (fun i ↦ d i ^ 2) (fun i ↦ d i ^ 2)) := by
    change symplecticLineWeightMatrix d * symplecticLineWeightMatrix d = _
    rw [symplecticLineWeightMatrix, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    cases i <;> simp [pow_two]
  change pairedWeightedSplitBlock (Z := Z) W D * pairedWeightedSplitBlock (Z := Z) W D = _
  simp only [pairedWeightedSplitBlock, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, zero_add, add_zero, Matrix.fromRows_mul_fromCols,
    Matrix.fromCols_mul_fromRows, hleft, hright, hw]
  rw [show (0 : Matrix Z Z R) = Matrix.diagonal (fun _ : Z ↦ (0 : R)) from Matrix.diagonal_zero.symm]
  simp only [Matrix.fromBlocks_diagonal]
  rfl

/-- Section 4's diagonal-centralizer theorem applies to the square of the
paired split matrix, over every real algebra, including nonreduced algebras. -/
theorem pairedSymplecticSplit_centralizer_support [Algebra ℝ R]
    (d : I → ℝ) (X : Matrix (((I ⊕ I) ⊕ Z) ⊕ (I ⊕ I)) (((I ⊕ I) ⊕ Z) ⊕ (I ⊕ I)) R)
    (hX : Commute X (pairedWeightedSplitBlock (Z := Z)
      (symplecticLineWeightMatrix (fun i ↦ algebraMap ℝ R (d i))) (symplecticSignMatrix I R))) :
    ∀ i j, pairedSymplecticSplitSquareWeights (Z := Z) d i ≠
      pairedSymplecticSplitSquareWeights (Z := Z) d j → X i j = 0 := by
  have hs := hX.pow_right 2
  rw [pow_two, pairedSymplecticSplit_square] at hs
  have hw : pairedSymplecticSplitSquareWeights (Z := Z) (fun i ↦ algebraMap ℝ R (d i)) =
      fun j ↦ algebraMap ℝ R (pairedSymplecticSplitSquareWeights (Z := Z) d j) := by
    funext j
    rcases j with ((i | i) | z) | (i | i) <;>
      simp [pairedSymplecticSplitSquareWeights, map_pow]
  rw [hw] at hs
  exact (SectionFour.commute_realDiagonal_iff_support _ X).mp hs

end ClassicalFPP
