import AlgebraicFPP.FrameColumns
import ClassicalFPP.SectionSixCompactGrading
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.Star.Real

/-! The kernel of the real grading consists of precisely the coordinates
of content zero. -/

noncomputable section
open Matrix
open scoped Matrix Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 840000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrthogonalReflection
open SectionSix

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

local notation "N" => OrthogonalCompactIndex E I F K
local notation "D" => realOrthogonalSignatureMatrix E I F K
local notation "T" => signatureRotationMatrix E I F K
local notation "c" => signatureCompactWeight E I F K

variable (a : I → ℝ) (b : K → ℝ)

theorem row_norm :
    (compactRowRotation E I a)ᵀ * compactRowRotation E I a =
      diagonal (fun i ↦ (compactRowWeight E I a i) ^ 2) := by
  rw [compactRowRotation,compactPairRotation]
  simp only [fromBlocks_transpose,transpose_zero,transpose_neg,diagonal_transpose,
    fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,
    Matrix.neg_mul,Matrix.mul_neg,neg_neg,diagonal_mul_diagonal]
  ext (i|i|i) (j|j|j) <;>
    simp [fromBlocks,diagonal_apply,compactRowWeight,sq]

theorem rotation_norm :
    ((T) a b)ᵀ * (T) a b = diagonal (fun i ↦ ((c) a b i) ^ 2) := by
  rw [signatureRotationMatrix]
  simp only [fromBlocks_transpose,transpose_zero,fromBlocks_multiply,Matrix.mul_zero,
    Matrix.zero_mul,zero_add,add_zero,row_norm]
  ext (i|i) (j|j) <;>
    simp [fromBlocks,diagonal_apply,signatureCompactWeight]

theorem rotation_skew : ((T) a b)ᵀ = -(T) a b := by
  simp [signatureRotationMatrix,fromBlocks_transpose,compactRowRotation_transpose,fromBlocks_neg]

theorem rotation_kernel {J : Type} (M : Matrix (N) J ℝ) :
    (T) a b * M = 0 ↔ ∀ n j, (c) a b n ≠ 0 → M n j = 0 := by
  have ht : ((T) a b)ᴴ = ((T) a b)ᵀ := by ext; simp
  rw [← Matrix.conjTranspose_mul_self_mul_eq_zero,ht,rotation_norm]
  constructor
  · intro he n j hn
    have h := Matrix.ext_iff.mpr he n j
    rw [diagonal_mul,Matrix.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hn)
  intro he
  ext n j
  rw [diagonal_mul,Matrix.zero_apply]
  by_cases hn : (c) a b n = 0
  · simp [hn]
  rw [he _ _ hn,mul_zero]

end ClassicalFPP.OrthogonalReflection
