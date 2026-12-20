import ClassicalFPP.MatrixSymplecticComplexBlocks

/-! The two signed halves of the actual compact ordinary-Levi matrix agree. -/

noncomputable section

open Matrix
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

/-- In the real mixed Cartan frame, the two diagonal halves of the
generic full compact ordinary-Levi matrix are equal. -/
theorem centralOriginalOrdinaryCompact_equal_signed_blocks :
    let O := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
    let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
      (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
    let Cinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
    let X := Cinv * centralOriginalOrdinaryGenericMatrix s hs * C
    X.toBlocks₁₁ = X.toBlocks₂₂ := by
  let O := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
  let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
  let Cinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
  let M := centralOriginalOrdinaryGenericMatrix s hs
  let J := Matrix.J (Fin n) O
  have hleft : C * Cinv = 1 := by
    change (centralRealCartanChange s hs).val.map (algebraMap ℝ O) *
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O) = 1
    rw [← Matrix.map_mul]
    have he := congrArg (fun X : Matrix.symplecticGroup (Fin n) ℝ ↦
      X.val.map (algebraMap ℝ O))
        (mul_inv_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one,
      Matrix.map_one (algebraMap ℝ O) (map_zero _) (map_one _)] using he
  have hright : Cinv * C = 1 := by
    change ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O) *
      (centralRealCartanChange s hs).val.map (algebraMap ℝ O) = 1
    rw [← Matrix.map_mul]
    have he := congrArg (fun X : Matrix.symplecticGroup (Fin n) ℝ ↦
      X.val.map (algebraMap ℝ O))
        (inv_mul_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one,
      Matrix.map_one (algebraMap ℝ O) (map_zero _) (map_one _)] using he
  have hM : Commute M J :=
    compact_symplectic_commute_J M
      (SymplecticGroup.mem_iff'.mpr
        (centralOriginalOrdinaryGenericMatrix_symplectic s hs))
      (centralOriginalOrdinaryGenericMatrix_orthogonal s hs)
  have hC0 : Commute (centralRealCartanChange s hs).val (Matrix.J (Fin n) ℝ) :=
    compact_symplectic_commute_J _ (centralRealCartanChange s hs).property
      (centralRealCartanChange_orthogonal s hs)
  have hC : Commute C J := by
    change C * J = J * C
    have he := congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦
      X.map (algebraMap ℝ O)) hC0.eq
    simpa only [Matrix.map_mul, Matrix.map_J, C, J] using he
  have hCinv : Commute Cinv J := by
    change Cinv * J = J * Cinv
    calc
      Cinv * J = Cinv * (J * (C * Cinv)) := by rw [hleft, Matrix.mul_one]
      _ = Cinv * (J * C) * Cinv := by simp only [Matrix.mul_assoc]
      _ = Cinv * (C * J) * Cinv := by rw [hC.eq]
      _ = J * Cinv := by
        rw [← Matrix.mul_assoc Cinv C J, hright, Matrix.one_mul]
  have hX : Commute (Cinv * M * C) J := by
    change Cinv * M * C * J = J * (Cinv * M * C)
    calc
      Cinv * M * C * J = Cinv * M * (J * C) := by rw [← hC.eq]; simp only [Matrix.mul_assoc]
      _ = Cinv * (J * M) * C := by rw [← hM.eq]; simp only [Matrix.mul_assoc]
      _ = (J * Cinv) * M * C := by rw [← hCinv.eq]; simp only [Matrix.mul_assoc]
      _ = J * (Cinv * M * C) := by simp only [Matrix.mul_assoc]
  exact diagonal_blocks_eq_of_commute_J (Cinv * M * C) hX

/-- The generic full compact ordinary-Levi matrix is obtained by
repeating its positive block in the two signed symplectic halves. -/
theorem centralOriginalOrdinaryCompact_repeated_positive_block :
    let O := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
    let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
      (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
    let Cinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
    let X := Cinv * centralOriginalOrdinaryGenericMatrix s hs * C
    X = Matrix.fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₁₁ := by
  let O := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
  let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
  let Cinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
  let X := Cinv * centralOriginalOrdinaryGenericMatrix s hs * C
  have h12 : X.toBlocks₁₂ = 0 := by
    ext i j
    change X (.inl i) (.inr j) = 0
    exact centralOriginalOrdinaryCompact_axis_block_support s hs (.inl i) (.inr j)
      (by simp [centralRegularSplitSameBlock])
  have h21 : X.toBlocks₂₁ = 0 := by
    ext i j
    change X (.inr i) (.inl j) = 0
    exact centralOriginalOrdinaryCompact_axis_block_support s hs (.inr i) (.inl j)
      (by simp [centralRegularSplitSameBlock])
  have hd : X.toBlocks₁₁ = X.toBlocks₂₂ :=
    centralOriginalOrdinaryCompact_equal_signed_blocks s hs
  calc
    X = Matrix.fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks X).symm
    _ = Matrix.fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₁₁ := by rw [h12, h21, ← hd]

end ClassicalFPP.SectionFour
