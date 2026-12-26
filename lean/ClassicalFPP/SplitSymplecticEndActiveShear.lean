import ClassicalFPP.SplitSymplecticEndRealLeviMatrix
import ClassicalFPP.SplitSymplecticEndLeviAction

/-! A symplectic shear carrying the original active line to the compact-coordinate line. -/

noncomputable section

open Matrix
open scoped Matrix
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

variable (n : ℕ) (i : Fin n)

private def activeShearBlock : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.single i i 1

/-- The shear of the distinguished symplectic pair. -/
def activeShearMatrix : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 0 (activeShearBlock n i) 1

/-- The inverse shear matrix. -/
def activeShearInverseMatrix : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 0 (-(activeShearBlock n i)) 1

theorem activeShearMatrix_mul_inverse :
    activeShearMatrix n i * activeShearInverseMatrix n i = 1 := by
  simp [activeShearMatrix, activeShearInverseMatrix,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

theorem activeShearInverseMatrix_mul :
    activeShearInverseMatrix n i * activeShearMatrix n i = 1 := by
  simp [activeShearMatrix, activeShearInverseMatrix,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

theorem activeShearMatrix_mem_symplectic :
    activeShearMatrix n i ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [SymplecticGroup.mem_iff]
  simp [activeShearMatrix, activeShearBlock, Matrix.J,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose,
    Matrix.transpose_single]

theorem activeShearInverseMatrix_mem_symplectic :
    activeShearInverseMatrix n i ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [SymplecticGroup.mem_iff]
  simp [activeShearInverseMatrix, activeShearBlock, Matrix.J,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose,
    Matrix.transpose_single]

/-- The shear as an element of the real symplectic group. -/
def activeShear : Matrix.symplecticGroup (Fin n) ℝ :=
  ⟨activeShearMatrix n i, activeShearMatrix_mem_symplectic n i⟩

def activeShearInverse : Matrix.symplecticGroup (Fin n) ℝ :=
  ⟨activeShearInverseMatrix n i,
    activeShearInverseMatrix_mem_symplectic n i⟩

theorem activeShear_inverse :
    activeShearInverse n i = (activeShear n i)⁻¹ := by
  apply (mul_right_cancel (b := activeShear n i))
  rw [inv_mul_cancel]
  apply Subtype.ext
  exact activeShearInverseMatrix_mul n i

/-- The active real coordinate vector is carried to the sum of the two
vectors in its symplectic pair. -/
theorem activeShearMatrix_line :
    activeShearMatrix n i *ᵥ
        (Pi.single (Sum.inl i) (1 : ℝ) :
          (Fin n ⊕ Fin n) → ℝ) =
      Sum.elim (Pi.single i 1) (Pi.single i 1) := by
  rw [Matrix.mulVec_single_one]
  funext j
  rcases j with j | j <;>
    simp [activeShearMatrix, activeShearBlock,
      Matrix.fromBlocks, Matrix.one_apply, Matrix.single_apply,
      Pi.single_apply, eq_comm]

/-- The shear acts as the identity on the symplectic coordinates away from
the distinguished pair. -/
theorem activeShearMatrix_residual (m : ℕ) :
    (activeShearMatrix (m + 1) (0 : Fin (m + 1))).submatrix
      (realEndResidualIndex m) (realEndResidualIndex m) = 1 := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [activeShearMatrix, activeShearBlock, realEndResidualIndex,
      Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.one_apply,
      Fin.succ_ne_zero, eq_comm]

theorem activeShearInverseMatrix_residual (m : ℕ) :
    (activeShearInverseMatrix (m + 1) (0 : Fin (m + 1))).submatrix
      (realEndResidualIndex m) (realEndResidualIndex m) = 1 := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [activeShearInverseMatrix, activeShearBlock, realEndResidualIndex,
      Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.one_apply,
      Fin.succ_ne_zero, eq_comm]

private def activeSumLineReal (m : ℕ) :
    (Fin (m + 1) ⊕ Fin (m + 1)) → ℝ :=
  Sum.elim (Pi.single 0 1) (Pi.single 0 1)

/-- Conjugation by the shear changes the original real line parabolic to
the stabilizer of the sum line, preserving its active-line scalar. -/
theorem activeShear_conjugate_line (m : ℕ)
    (p : realLineParabolic (m + 1) (0 : Fin (m + 1))) :
    (activeShear (m + 1) 0 * p.val * activeShearInverse (m + 1) 0).val *ᵥ
        activeSumLineReal m =
      realLineScalar (m + 1) 0 p • activeSumLineReal m := by
  let e₀ : (Fin (m + 1) ⊕ Fin (m + 1)) → ℝ :=
    Pi.single (Sum.inl 0) 1
  have hforward : activeShearMatrix (m + 1) 0 *ᵥ e₀ =
      activeSumLineReal m := activeShearMatrix_line (m + 1) 0
  have hback : activeShearInverseMatrix (m + 1) 0 *ᵥ
      activeSumLineReal m = e₀ := by
    rw [← hforward, Matrix.mulVec_mulVec,
      activeShearInverseMatrix_mul, Matrix.one_mulVec]
  change (activeShearMatrix (m + 1) 0 * p.val.val *
      activeShearInverseMatrix (m + 1) 0) *ᵥ activeSumLineReal m = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hback,
    realLineScalar_action, Matrix.mulVec_smul, hforward]

/-- The same line comparison holds for every real matrix preserving the
active line, without imposing a symplectic condition. -/
theorem activeShear_conjugate_line_linear (m : ℕ)
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
    (b : ℝ)
    (hY : Y *ᵥ (Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℝ)) =
      b • Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℝ)) :
    (activeShearMatrix (m + 1) 0 * Y *
      activeShearInverseMatrix (m + 1) 0) *ᵥ activeSumLineReal m =
      b • activeSumLineReal m := by
  let e₀ : (Fin (m + 1) ⊕ Fin (m + 1)) → ℝ :=
    Pi.single (Sum.inl 0) 1
  have hforward : activeShearMatrix (m + 1) 0 *ᵥ e₀ =
      activeSumLineReal m := activeShearMatrix_line (m + 1) 0
  have hback : activeShearInverseMatrix (m + 1) 0 *ᵥ
      activeSumLineReal m = e₀ := by
    rw [← hforward, Matrix.mulVec_mulVec,
      activeShearInverseMatrix_mul, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hback, hY, Matrix.mulVec_smul, hforward]

private theorem activeShearMatrix_residual_row (m : ℕ)
    (a : Fin m ⊕ Fin m)
    (b : Fin (m + 1) ⊕ Fin (m + 1)) :
    activeShearMatrix (m + 1) 0 (realEndResidualIndex m a) b =
      (1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
        (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
        (realEndResidualIndex m a) b := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp [activeShearMatrix, activeShearBlock, realEndResidualIndex,
      Matrix.fromBlocks, Matrix.one_apply,
      Fin.succ_ne_zero, eq_comm]

private theorem activeShearInverseMatrix_residual_col (m : ℕ)
    (a : Fin (m + 1) ⊕ Fin (m + 1))
    (b : Fin m ⊕ Fin m) :
    activeShearInverseMatrix (m + 1) 0 a (realEndResidualIndex m b) =
      (1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
        (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
        a (realEndResidualIndex m b) := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp [activeShearInverseMatrix, activeShearBlock, realEndResidualIndex,
      Matrix.fromBlocks, Matrix.one_apply,
      Fin.succ_ne_zero, eq_comm]

/-- Conjugation by the active shear leaves every entry of the
complementary symplectic block unchanged. -/
theorem activeShear_conjugate_residual (m : ℕ)
    (A : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ) :
    (activeShearMatrix (m + 1) 0 * A *
      activeShearInverseMatrix (m + 1) 0).submatrix
        (realEndResidualIndex m) (realEndResidualIndex m) =
      A.submatrix (realEndResidualIndex m) (realEndResidualIndex m) := by
  ext a b
  change (activeShearMatrix (m + 1) 0 * A *
      activeShearInverseMatrix (m + 1) 0)
        (realEndResidualIndex m a) (realEndResidualIndex m b) =
      A (realEndResidualIndex m a) (realEndResidualIndex m b)
  calc
    _ = ((activeShearMatrix (m + 1) 0 * A) *
          (1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
            (Fin (m + 1) ⊕ Fin (m + 1)) ℝ))
        (realEndResidualIndex m a) (realEndResidualIndex m b) := by
          simp only [Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro c _
          rw [activeShearInverseMatrix_residual_col]
    _ = (activeShearMatrix (m + 1) 0 * A)
        (realEndResidualIndex m a) (realEndResidualIndex m b) := by
          rw [Matrix.mul_one]
    _ = ((1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
          (Fin (m + 1) ⊕ Fin (m + 1)) ℝ) * A) (realEndResidualIndex m a)
        (realEndResidualIndex m b) := by
          simp only [Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro c _
          rw [activeShearMatrix_residual_row]
    _ = _ := by rw [Matrix.one_mul]

end ClassicalFPP.SplitSymplecticEnd
