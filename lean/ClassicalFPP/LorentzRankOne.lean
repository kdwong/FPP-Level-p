import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basis

noncomputable section

open Matrix LieAlgebra

namespace ClassicalFPP.LorentzRankOne

variable {I : Type*} [Fintype I] [DecidableEq I]

attribute [local instance] LieRing.ofAssociativeRing

/-- A boost between a spatial axis and the time axis. -/
def boost (i : I) : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ :=
  Matrix.single (Sum.inl i : I ⊕ Unit) (Sum.inr () : I ⊕ Unit) 1 +
    Matrix.single (Sum.inr () : I ⊕ Unit) (Sum.inl i : I ⊕ Unit) 1

/-- The oriented compact infinitesimal rotation from the first spatial axis to the second. -/
def rotation (i j : I) : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ :=
  Matrix.single (Sum.inl i : I ⊕ Unit) (Sum.inl j : I ⊕ Unit) 1 -
    Matrix.single (Sum.inl j : I ⊕ Unit) (Sum.inl i : I ⊕ Unit) 1

theorem boost_mem (i : I) : boost i ∈ LieAlgebra.Orthogonal.so' I Unit ℝ := by
  rw [LieAlgebra.Orthogonal.so', mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  change (boost i)ᵀ * LieAlgebra.Orthogonal.indefiniteDiagonal I Unit ℝ =
    LieAlgebra.Orthogonal.indefiniteDiagonal I Unit ℝ * -(boost i)
  ext (a | a) (b | b) <;>
    simp [boost, LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.single_apply, eq_comm] <;> split_ifs <;> norm_num

theorem rotation_mem (i j : I) : rotation i j ∈ LieAlgebra.Orthogonal.so' I Unit ℝ := by
  rw [LieAlgebra.Orthogonal.so', mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  change (rotation i j)ᵀ * LieAlgebra.Orthogonal.indefiniteDiagonal I Unit ℝ =
    LieAlgebra.Orthogonal.indefiniteDiagonal I Unit ℝ * -(rotation i j)
  ext (a | a) (b | b) <;>
    simp [rotation, LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.single_apply]

theorem boost_boost {i j : I} (hij : i ≠ j) : ⁅boost i, boost j⁆ = rotation i j := by
  simp [Ring.lie_def, boost, rotation, mul_add, add_mul, Matrix.single_mul_single_of_ne, hij, hij.symm]

theorem boost_rotation {i j : I} (hij : i ≠ j) : ⁅boost i, rotation i j⁆ = boost j := by
  simp [Ring.lie_def, boost, rotation, mul_add, add_mul, mul_sub, sub_mul,
    Matrix.single_mul_single_of_ne, hij, hij.symm, add_comm]

/-- The positive restricted-root vector in the fixed normalization. -/
def positiveRoot (i j : I) : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ :=
  (1 / 2 : ℝ) • (boost j + rotation i j)

theorem positiveRoot_weight {i j : I} (hij : i ≠ j) : ⁅boost i, positiveRoot i j⁆ = positiveRoot i j := by
  rw [positiveRoot, lie_smul, lie_add, boost_boost hij, boost_rotation hij, add_comm]

end ClassicalFPP.LorentzRankOne
