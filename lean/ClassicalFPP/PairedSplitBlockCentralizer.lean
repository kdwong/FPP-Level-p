import SharedGK.Modules.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.NoncommRing

/-! The paired compact factors centralize the weighted off-diagonal split operator. -/

noncomputable section
open Matrix

set_option autoImplicit false

namespace ClassicalFPP

variable {I Z R : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
  [DecidableEq Z] [Ring R]

/-- The product matrix on the line, residual, and paired negative
spaces, with its prescribed negative conjugation. -/
def pairedCompactBlock (L : Matrix I I R) (T : Matrix Z Z R) (D : Matrix I I R) :
    Matrix ((I ⊕ Z) ⊕ I) ((I ⊕ Z) ⊕ I) R :=
  Matrix.fromBlocks (Matrix.fromBlocks L 0 0 T) 0 0 (D * L * D)

/-- The split operator pairs the first and third spaces through the
weight matrix and kills the residual space. -/
def pairedWeightedSplitBlock (W D : Matrix I I R) :
    Matrix ((I ⊕ Z) ⊕ I) ((I ⊕ Z) ⊕ I) R :=
  Matrix.fromBlocks (0 : Matrix (I ⊕ Z) (I ⊕ Z) R)
    (Matrix.fromRows (W * D) (0 : Matrix Z I R))
    (Matrix.fromCols (D * W) (0 : Matrix I Z R)) 0

/-- A line action commuting with the line weights, together with any
residual action, centralizes the actual paired split form. -/
theorem pairedCompactBlock_commutes_split
    (L : Matrix I I R) (T : Matrix Z Z R) (W D : Matrix I I R)
    (hD : D * D = 1) (hLW : Commute L W) :
    Commute (pairedCompactBlock L T D) (pairedWeightedSplitBlock (Z := Z) W D) := by
  have hleft : L * (W * D) = (W * D) * (D * L * D) := by
    calc
      _ = W * L * D := by rw [← mul_assoc, hLW.eq]
      _ = W * (D * D) * L * D := by rw [hD, mul_one]
      _ = (W * D) * (D * L * D) := by noncomm_ring
  have hright : (D * L * D) * (D * W) = (D * W) * L := by
    calc
      _ = D * L * (D * D) * W := by noncomm_ring
      _ = D * (L * W) := by rw [hD, mul_one, mul_assoc]
      _ = D * (W * L) := by rw [hLW.eq]
      _ = (D * W) * L := by rw [mul_assoc]
  show pairedCompactBlock L T D * pairedWeightedSplitBlock (Z := Z) W D =
    pairedWeightedSplitBlock (Z := Z) W D * pairedCompactBlock L T D
  simp only [pairedCompactBlock, pairedWeightedSplitBlock, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul,
    Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, hleft, hright]

end ClassicalFPP
