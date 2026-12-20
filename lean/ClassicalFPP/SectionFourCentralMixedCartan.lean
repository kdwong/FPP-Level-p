import ClassicalFPP.RealMixedCartan
import ClassicalFPP.SectionFourCentralContents
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Real split directions centralizing the actual central compact parameter. -/

noncomputable section
open Matrix
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

private def centralPairIndex (i : Fin n) : Fin n :=
  if i.val < s ∨ n - s ≤ i.val then i.rev else i

include hs in
private theorem centralPairIndex_involutive : Function.Involutive (centralPairIndex (n := n) s) := by
  intro i
  have hp : (i.rev.val < s ∨ n - s ≤ i.rev.val) ↔ (i.val < s ∨ n - s ≤ i.val) := by
    simp only [Fin.val_rev]
    omega
  by_cases hi : i.val < s ∨ n - s ≤ i.val
  · simp only [centralPairIndex, if_pos hi, if_pos (hp.mpr hi), Fin.rev_rev]
  · simp only [centralPairIndex, if_neg hi]

/-- Exchange the first s axes with their mirrored last s axes, and fix
all remaining axes. -/
def centralPairedAxes : Equiv.Perm (Fin n) :=
  { toFun := centralPairIndex s
    invFun := centralPairIndex s
    left_inv := centralPairIndex_involutive s hs
    right_inv := centralPairIndex_involutive s hs }

theorem centralPairedAxes_apply (i : Fin n) :
    centralPairedAxes s hs i = if i.val < s ∨ n - s ≤ i.val then i.rev else i := rfl

theorem centralPairedAxes_inverse : (centralPairedAxes s hs)⁻¹ = centralPairedAxes s hs := rfl

/-- The real permutation matrix of the paired-axis involution. -/
def centralPairedMatrix : Matrix (Fin n) (Fin n) ℝ := (centralPairedAxes s hs).permMatrix ℝ

theorem centralPairedMatrix_entry (i j : Fin n) :
    centralPairedMatrix s hs i j = if centralPairedAxes s hs i = j then 1 else 0 := by
  simp [centralPairedMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]

theorem centralPairedMatrix_transpose :
    (centralPairedMatrix s hs).transpose = centralPairedMatrix s hs := by
  rw [centralPairedMatrix, Matrix.transpose_permMatrix, centralPairedAxes_inverse]

theorem centralPairedMatrix_square : centralPairedMatrix s hs * centralPairedMatrix s hs = 1 := by
  have h : centralPairedAxes s hs * centralPairedAxes s hs = 1 := by
    nth_rw 1 [← centralPairedAxes_inverse s hs]
    exact inv_mul_cancel _
  rw [centralPairedMatrix, ← Matrix.permMatrix_mul, h, Matrix.permMatrix_one]

theorem centralPairedMatrix_diagonal_commute (d : Fin n → ℝ)
    (hd : ∀ i, d (centralPairedAxes s hs i) = d i) :
    centralPairedMatrix s hs * Matrix.diagonal d =
      Matrix.diagonal d * centralPairedMatrix s hs := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, centralPairedMatrix_entry]
  by_cases h : centralPairedAxes s hs i = j
  · have he : d j = d i := h ▸ hd i
    simp [h, he]
  · simp [h]

theorem centralPairedMatrix_diagonal_neg (l : Fin n → ℝ)
    (hl : ∀ i, l (centralPairedAxes s hs i) = -l i) :
    centralPairedMatrix s hs * Matrix.diagonal l =
      -(Matrix.diagonal l * centralPairedMatrix s hs) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.neg_apply, Matrix.diagonal_mul, centralPairedMatrix_entry]
  by_cases h : centralPairedAxes s hs i = j
  · have he : l j = -l i := h ▸ hl i
    simp [h, he]
  · simp [h]

/-- The actual real orthogonal symplectic change of basis for the paired axes. -/
def centralRealCartanChange : Matrix.symplecticGroup (Fin n) ℝ :=
  RealMixedCartan.element (centralPairedMatrix s hs)
    (centralPairedMatrix_transpose s hs) (centralPairedMatrix_square s hs)

theorem centralRealCartanChange_orthogonal :
    (centralRealCartanChange s hs).val.transpose * (centralRealCartanChange s hs).val = 1 :=
  RealMixedCartan.change_orthogonal _ (centralPairedMatrix_transpose s hs)
    (centralPairedMatrix_square s hs)

theorem centralRealCartanChange_split (d : Fin n → ℝ)
    (hd : ∀ i, d (centralPairedAxes s hs i) = d i) :
    (centralRealCartanChange s hs).val * RealMixedCartan.splitDiagonal (Matrix.diagonal d) *
      ((centralRealCartanChange s hs)⁻¹).val =
        RealMixedCartan.splitElement (centralPairedMatrix s hs) (Matrix.diagonal d) := by
  rw [centralRealCartanChange, RealMixedCartan.element_inverse]
  exact RealMixedCartan.conjugate_split _ _ (centralPairedMatrix_square s hs)
    (centralPairedMatrix_diagonal_commute s hs d hd)

theorem central_normal_content_paired_neg {j b : ℕ} (μ : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) (i : Fin n) :
    signedContent μ (centralPairedAxes s hs i) = -signedContent μ i := by
  have hf := central_normal_signedContent μ hlen hform
  by_cases hi : i.val < s
  · have hir : n - s ≤ i.rev.val := by simp only [Fin.val_rev]; omega
    rw [centralPairedAxes_apply, if_pos (Or.inl hi), hf, hf,
      if_pos hi, if_neg (by omega), if_neg (by omega)]
    norm_num
  · by_cases hir : n - s ≤ i.val
    · have hri : i.rev.val < s := by simp only [Fin.val_rev]; omega
      rw [centralPairedAxes_apply, if_pos (Or.inr hir), hf, hf,
        if_pos hri, if_neg hi, if_neg (by omega)]
      norm_num
    · rw [centralPairedAxes_apply, if_neg (not_or.mpr ⟨hi, hir⟩), hf,
        if_neg hi, if_pos (by omega)]
      norm_num

/-- Every constructed real split direction centralizes the actual
compact parameter of the central normal form. -/
theorem central_normal_real_split_commute {j b : ℕ} (μ : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (d : Fin n → ℝ) :
    let L := Matrix.diagonal (fun i ↦ (signedContent μ i : ℝ))
    let A := RealMixedCartan.splitElement (centralPairedMatrix s hs) (Matrix.diagonal d)
    RealMixedCartan.compactElement L * A = A * RealMixedCartan.compactElement L := by
  apply RealMixedCartan.compact_split_commute
  · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  · exact centralPairedMatrix_diagonal_neg s hs _
      (central_normal_content_paired_neg s hs μ hlen hform)

end ClassicalFPP.SectionFour
