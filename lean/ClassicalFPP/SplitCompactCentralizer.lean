import ClassicalFPP.RealMixedCartan
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The full compact centralizer of a positive split diagonal form,
over an arbitrary commutative real algebra. -/

noncomputable section
open Matrix

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.OrdinaryInduction

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {R : Type*} [CommRing R] [Algebra ℝ R]
local notation "Mat" => Matrix I I R
local notation "BigMat" => Matrix (I ⊕ I) (I ⊕ I) R

/-- The positive and negative split weights in the original matrix frame. -/
def splitDiagonalWeights (d : I → ℝ) : I ⊕ I → R :=
  Sum.elim (fun i ↦ algebraMap ℝ R (d i)) (fun i ↦ -algebraMap ℝ R (d i))

theorem split_compact_off_diagonal_zero (d : I → ℝ) (hd : ∀ i, 0 < d i)
    (M : BigMat)
    (hc : M * Matrix.diagonal (splitDiagonalWeights d) =
      Matrix.diagonal (splitDiagonalWeights d) * M) :
    M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0 := by
  constructor
  · ext i j
    have he := congrArg (fun X : BigMat ↦ X (Sum.inl i) (Sum.inr j)) hc
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    change M (Sum.inl i) (Sum.inr j) * (-algebraMap ℝ R (d j)) =
      algebraMap ℝ R (d i) * M (Sum.inl i) (Sum.inr j) at he
    have hz : (d i + d j) • M (Sum.inl i) (Sum.inr j) = (0 : R) := by
      rw [Algebra.smul_def, map_add]
      linear_combination -he
    exact (smul_eq_zero.mp hz).resolve_left (ne_of_gt (add_pos (hd i) (hd j)))
  · ext i j
    have he := congrArg (fun X : BigMat ↦ X (Sum.inr i) (Sum.inl j)) hc
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    change M (Sum.inr i) (Sum.inl j) * algebraMap ℝ R (d j) =
      (-algebraMap ℝ R (d i)) * M (Sum.inr i) (Sum.inl j) at he
    have hz : (d i + d j) • M (Sum.inr i) (Sum.inl j) = (0 : R) := by
      rw [Algebra.smul_def, map_add]
      linear_combination he
    exact (smul_eq_zero.mp hz).resolve_left (ne_of_gt (add_pos (hd i) (hd j)))

/-- The compact symplectic centralizer is the doubled orthogonal
centralizer on the positive eigenspaces. This description retains all
components and is valid over every commutative real algebra. -/
theorem split_compact_centralizer_iff (d : I → ℝ) (hd : ∀ i, 0 < d i) (M : BigMat) :
    (M.transpose * Matrix.J I R * M = Matrix.J I R ∧ M.transpose * M = 1 ∧
      M * Matrix.diagonal (splitDiagonalWeights d) =
        Matrix.diagonal (splitDiagonalWeights d) * M) ↔
    ∃ A : Mat, M = Matrix.fromBlocks A 0 0 A ∧ A.transpose * A = 1 ∧
      A * Matrix.diagonal (fun i ↦ algebraMap ℝ R (d i)) =
        Matrix.diagonal (fun i ↦ algebraMap ℝ R (d i)) * A := by
  constructor
  · rintro ⟨hsp, ho, hc⟩
    obtain ⟨h12, h21⟩ := split_compact_off_diagonal_zero d hd M hc
    let A := M.toBlocks₁₁
    let D := M.toBlocks₂₂
    have hM : M = Matrix.fromBlocks A 0 0 D := by
      rw [← Matrix.fromBlocks_toBlocks M, h12, h21]
    have hA : A.transpose * A = 1 := by
      have h := congrArg Matrix.toBlocks₁₁ ho
      have h1 : (1 : BigMat).toBlocks₁₁ = (1 : Mat) := by
        ext i j
        simp [Matrix.toBlocks₁₁, Matrix.one_apply]
      simpa only [hM, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        Matrix.toBlocks_fromBlocks₁₁, h1] using h
    have hAD : A.transpose * D = 1 := by
      have h := congrArg Matrix.toBlocks₁₂ hsp
      simpa only [hM, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_zero, zero_add,
        add_zero, Matrix.toBlocks_fromBlocks₁₂, neg_inj] using h
    have hAA : A * A.transpose = 1 := mul_eq_one_comm.mp hA
    have hDA : D = A := by
      calc
        D = (A * A.transpose) * D := by rw [hAA, Matrix.one_mul]
        _ = A * (A.transpose * D) := Matrix.mul_assoc _ _ _
        _ = A := by rw [hAD, Matrix.mul_one]
    refine ⟨A, by simpa only [hDA] using hM, hA, ?_⟩
    have h := congrArg Matrix.toBlocks₁₁ hc
    simpa only [hM, splitDiagonalWeights, ← Matrix.fromBlocks_diagonal,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.toBlocks_fromBlocks₁₁] using h
  · rintro ⟨A, rfl, ho, hc⟩
    have hdiag : Matrix.diagonal (splitDiagonalWeights (R := R) d) =
        Matrix.fromBlocks (Matrix.diagonal (fun i ↦ algebraMap ℝ R (d i))) 0 0
          (-Matrix.diagonal (fun i ↦ algebraMap ℝ R (d i))) := by
      rw [Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
      rfl
    constructor
    · simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_zero, ho, zero_add, add_zero]
    · constructor
      · simpa only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
          Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
          zero_add, ho] using (Matrix.fromBlocks_one :
            Matrix.fromBlocks (1 : Mat) 0 0 (1 : Mat) = (1 : BigMat))
      · simp only [hdiag, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
          Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, hc, neg_zero]

end ClassicalFPP.OrdinaryInduction
