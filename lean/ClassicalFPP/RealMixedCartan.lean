import ClassicalFPP.SectionFourSymplecticCayley
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A real orthogonal symplectic conjugation for a mixed Cartan subgroup.

The split matrices constructed here commute with the prescribed compact
parameter. No assertion about inducing representations is assumed.
-/

noncomputable section
open Matrix LieAlgebra

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.RealMixedCartan

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ
local notation "BigMat" => Matrix (I ⊕ I) (I ⊕ I) ℝ

/-- The real coefficient in the orthogonal change of basis. -/
def coefficient : ℝ := Real.sqrt 2 / 2

theorem coefficient_squared : coefficient * coefficient = (1 / 2 : ℝ) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  dsimp [coefficient]
  nlinarith

/-- The change of basis attached to a symmetric involution. -/
def change (B : Mat) : BigMat :=
  coefficient • Matrix.fromBlocks 1 (-B) B 1

/-- The transpose of the real change of basis. -/
def reverse (B : Mat) : BigMat :=
  coefficient • Matrix.fromBlocks 1 B (-B) 1

/-- A split diagonal element before the change of basis. -/
def splitDiagonal (D : Mat) : BigMat := Matrix.fromBlocks D 0 0 (-D)

/-- The resulting real split element. -/
def splitElement (B D : Mat) : BigMat := Matrix.fromBlocks 0 (D * B) (D * B) 0

/-- The compact element determined by the original diagonal parameter. -/
def compactElement (L : Mat) : BigMat := Matrix.fromBlocks 0 (-L) L 0

theorem change_transpose (B : Mat) (hB : B.transpose = B) :
    (change B).transpose = reverse B := by
  simp only [change, reverse, Matrix.transpose_smul, Matrix.fromBlocks_transpose,
    Matrix.transpose_one, Matrix.transpose_neg, hB]

theorem change_mul_reverse (B : Mat) (hB : B * B = 1) :
    change B * reverse B = 1 := by
  simp only [change, reverse, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    coefficient_squared, Matrix.fromBlocks_multiply, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, hB,
    neg_add_cancel, add_neg_cancel]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply, Matrix.add_apply] <;> ring

theorem reverse_mul_change (B : Mat) (hB : B * B = 1) :
    reverse B * change B = 1 := by
  simpa only [change, reverse, neg_neg] using change_mul_reverse (-B) (by simpa using hB)

theorem change_orthogonal (B : Mat) (hs : B.transpose = B) (hi : B * B = 1) :
    (change B).transpose * change B = 1 := by
  rw [change_transpose B hs, reverse_mul_change B hi]

theorem change_symplectic (B : Mat) (hs : B.transpose = B) (hi : B * B = 1) :
    (change B).transpose * Matrix.J I ℝ * change B = Matrix.J I ℝ := by
  rw [change_transpose B hs]
  simp only [change, reverse, Matrix.J, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, coefficient_squared, Matrix.fromBlocks_multiply, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, hi, neg_add_cancel, add_neg_cancel, zero_add, add_zero]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply, Matrix.add_apply] <;> ring

/-- The actual real symplectic group element, including the chosen real matrix. -/
def element (B : Mat) (hs : B.transpose = B) (hi : B * B = 1) :
    Matrix.symplecticGroup I ℝ :=
  ⟨change B, SymplecticGroup.mem_iff'.mpr (change_symplectic B hs hi)⟩

theorem element_inverse (B : Mat) (hs : B.transpose = B) (hi : B * B = 1) :
    ((element B hs hi)⁻¹).val = reverse B := by
  rw [SymplecticGroup.coe_inv']
  exact Matrix.inv_eq_left_inv (reverse_mul_change B hi)

theorem conjugate_split (B D : Mat) (hi : B * B = 1) (hc : B * D = D * B) :
    change B * splitDiagonal D * reverse B = splitElement B D := by
  have hDBB : D * B * B = D := by
    rw [Matrix.mul_assoc, hi, Matrix.mul_one]
  simp only [change, reverse, splitDiagonal, splitElement, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, coefficient_squared, Matrix.fromBlocks_multiply,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg, hc, hDBB, zero_add, add_zero]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.add_apply] <;> ring

theorem compact_split_commute (B D L : Mat)
    (hDL : D * L = L * D) (hBL : B * L = -(L * B)) :
    compactElement L * splitElement B D = splitElement B D * compactElement L := by
  have h : D * B * L = -(L * (D * B)) := by
    rw [Matrix.mul_assoc, hBL, Matrix.mul_neg, ← Matrix.mul_assoc, hDL, Matrix.mul_assoc]
  simp only [compactElement, splitElement, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.neg_mul,
    Matrix.mul_neg, h, neg_neg, neg_zero]

theorem splitElement_transpose (B D : Mat)
    (hB : B.transpose = B) (hD : D.transpose = D) (hc : B * D = D * B) :
    (splitElement B D).transpose = splitElement B D := by
  simp only [splitElement, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_mul, hB, hD, hc]

theorem splitElement_mem_sp (B D : Mat)
    (hB : B.transpose = B) (hD : D.transpose = D) (hc : B * D = D * B) :
    splitElement B D ∈ LieAlgebra.Symplectic.sp I ℝ := by
  change splitElement B D ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℝ)
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (splitElement B D).transpose * Matrix.J I ℝ =
    Matrix.J I ℝ * (-splitElement B D)
  rw [splitElement_transpose B D hB hD hc]
  simp only [splitElement, Matrix.J, Matrix.fromBlocks_multiply, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, zero_add, add_zero, Matrix.fromBlocks_neg, neg_zero]

theorem splitElement_commute (B D E : Mat) (hi : B * B = 1)
    (hD : B * D = D * B) (hE : B * E = E * B) (hDE : D * E = E * D) :
    splitElement B D * splitElement B E = splitElement B E * splitElement B D := by
  have hm (U V : Mat) (hV : B * V = V * B) :
      U * B * (V * B) = U * V := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc U B V, hV,
      ← Matrix.mul_assoc, Matrix.mul_assoc (U * V), hi, Matrix.mul_one]
  simp only [splitElement, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, zero_add, add_zero, hm D E hE, hm E D hD, hDE]

/-- In the split frame, an anticommuting compact parameter is a real
rotation on each repeated positive eigenspace, with the same rotation
on the corresponding negative eigenspace. -/
theorem conjugate_compact (B L : Mat) (hi : B * B = 1)
    (hBL : B * L = -(L * B)) :
    reverse B * compactElement L * change B =
      Matrix.fromBlocks (-(L * B)) 0 0 (-(L * B)) := by
  have hLBB : L * B * B = L := by
    rw [Matrix.mul_assoc, hi, Matrix.mul_one]
  simp only [change, reverse, compactElement, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, coefficient_squared, Matrix.fromBlocks_multiply, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, hBL, hLBB, zero_add, add_zero]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.add_apply] <;> ring

end ClassicalFPP.RealMixedCartan
