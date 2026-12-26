import ClassicalFPP.MatrixCentralizerHopfIdeal

/-! Off-block matrix coefficients in a diagonal centralizer ideal. -/

noncomputable section

open Matrix

namespace ClassicalFPP

variable {K A I : Type*} [Field K] [CommRing A] [Algebra K A]
  [Fintype I] [DecidableEq I]

theorem centralizerDefect_diagonal_apply
    (M : Matrix I I A) (a : I → K) (i j : I) :
    centralizerDefect M (Matrix.diagonal a) i j =
      M i j * algebraMap K A (a j) - algebraMap K A (a i) * M i j := by
  simp [centralizerDefect, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- A matrix coefficient joining distinct eigenspaces belongs to the
centralizer ideal. -/
theorem matrixCentralizerIdeal_mem_entry_of_ne
    (M : Matrix I I A) (a : I → K) (i j : I) (hij : a i ≠ a j) :
    M i j ∈ matrixCentralizerIdeal M (Matrix.diagonal a) := by
  let J := matrixCentralizerIdeal M (Matrix.diagonal a)
  have hdef : centralizerDefect M (Matrix.diagonal a) i j ∈ J :=
    Ideal.subset_span ⟨(i, j), rfl⟩
  have hentry : algebraMap K A (a j - a i) * M i j ∈ J := by
    convert hdef using 1
    rw [centralizerDefect_diagonal_apply, map_sub]
    ring
  have hmul := J.mul_mem_left (algebraMap K A ((a j - a i)⁻¹)) hentry
  have hne : a j - a i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
  simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] using hmul

/-- The ideal of a diagonal matrix centralizer is generated exactly by
coefficients between distinct eigenspaces. -/
theorem matrixCentralizerIdeal_diagonal_eq_span
    (M : Matrix I I A) (a : I → K) :
    matrixCentralizerIdeal M (Matrix.diagonal a) =
      Ideal.span {x : A | ∃ i j : I, a i ≠ a j ∧ x = M i j} := by
  let S : Set A := {x | ∃ i j : I, a i ≠ a j ∧ x = M i j}
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro x ⟨⟨i, j⟩, rfl⟩
    change centralizerDefect M (Matrix.diagonal a) i j ∈ Ideal.span S
    rw [centralizerDefect_diagonal_apply]
    by_cases hij : a i = a j
    · simp [hij, mul_comm]
    · have hm : M i j ∈ Ideal.span S :=
        Ideal.subset_span ⟨i, j, hij, rfl⟩
      have hs := (Ideal.span S).mul_mem_left (algebraMap K A (a j - a i)) hm
      convert hs using 1 <;> simp [map_sub] <;> ring
  · apply Ideal.span_le.mpr
    rintro x ⟨i, j, hij, rfl⟩
    exact matrixCentralizerIdeal_mem_entry_of_ne M a i j hij

end ClassicalFPP
