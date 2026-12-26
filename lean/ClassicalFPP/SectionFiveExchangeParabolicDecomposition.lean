import ClassicalFPP.SectionFiveQuaternionicCompactBlocks
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Tactic.LinearCombination

/-! The upper-block decomposition of the symplectic self-adjoint matrices. -/

noncomputable section
open LieAlgebra Matrix
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

variable (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "Idx" => (I ⊕ J) ⊕ (I ⊕ J)
local notation "E" => quaternionicCompactBlockCoordinates I J
local notation "G" => Matrix.fromBlocks (Matrix.J I ℂ) 0 0 (Matrix.J J ℂ)

/-- On a single quaternionic line, symplectic self-adjointness forces
the matrix to be scalar. -/
theorem symplecticSelfAdjoint_finOne_eq_scalar
    (Y : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)
    (hY : Y.transpose * Matrix.J (Fin 1) ℂ = Matrix.J (Fin 1) ℂ * Y) :
    Y = Y (.inl 0) (.inl 0) • 1 := by
  have h₀₀ : Y (.inr 0) (.inl 0) = -Y (.inr 0) (.inl 0) := by
    simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_one] using
      congrFun (congrFun hY (.inl 0)) (.inl 0)
  have h₀₁ : Y (.inl 0) (.inl 0) = Y (.inr 0) (.inr 0) := by
    simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_one] using
      congrFun (congrFun hY (.inl 0)) (.inr 0)
  have h₁₁ : -Y (.inl 0) (.inr 0) = Y (.inl 0) (.inr 0) := by
    simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_one] using
      congrFun (congrFun hY (.inr 0)) (.inr 0)
  ext (i | i) (j | j)
  all_goals
    fin_cases i
    fin_cases j
  · simp [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  · have h : Y (.inl 0) (.inr 0) = 0 := by
      linear_combination (-1 / 2 : ℂ) * h₁₁
    simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h
  · have h : Y (.inr 0) (.inl 0) = 0 := by
      linear_combination (1 / 2 : ℂ) * h₀₀
    simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h
  · simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h₀₁.symm

/-- Every ambient matrix is the sum of an explicitly specified upper-block
matrix and an element of the original symplectic Lie algebra. -/
theorem symplectic_upper_compact_decomposition (X : Matrix Idx Idx ℂ) :
    ∃ P K : Matrix Idx Idx ℂ,
      X = P + K ∧ K ∈ LieAlgebra.Symplectic.sp (I ⊕ J) ℂ ∧
        E P = Matrix.fromBlocks (E X).toBlocks₁₁
          ((E X).toBlocks₁₂ - Matrix.J I ℂ * ((E X).toBlocks₂₁.transpose * Matrix.J J ℂ))
          0 (E X).toBlocks₂₂ ∧
        E K = Matrix.fromBlocks 0
          (Matrix.J I ℂ * ((E X).toBlocks₂₁.transpose * Matrix.J J ℂ))
          (E X).toBlocks₂₁ 0 := by
  let A := (E X).toBlocks₁₁
  let B := (E X).toBlocks₁₂
  let C := (E X).toBlocks₂₁
  let D := (E X).toBlocks₂₂
  let B₀ := Matrix.J I ℂ * (C.transpose * Matrix.J J ℂ)
  let Q := Matrix.fromBlocks A (B - B₀) 0 D
  let T := Matrix.fromBlocks 0 B₀ C 0
  have hB : Matrix.J I ℂ * B₀ = -(C.transpose * Matrix.J J ℂ) := by
    change Matrix.J I ℂ * (Matrix.J I ℂ * (C.transpose * Matrix.J J ℂ)) = _
    rw [← Matrix.mul_assoc, Matrix.J_squared, Matrix.neg_mul, Matrix.one_mul]
  have hC : B₀.transpose * Matrix.J I ℂ = -(Matrix.J J ℂ * C) := by
    dsimp only [B₀]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.J_transpose, Matrix.J_transpose]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [Matrix.mul_assoc, Matrix.J_squared, Matrix.mul_neg, Matrix.mul_one]
  have hT : T.transpose * G = G * (-T) := by
    simp [T, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_neg, hB, hC]
  have htranspose (Y : Matrix Idx Idx ℂ) : E Y.transpose = (E Y).transpose := rfl
  have hcompact : ((quaternionicCompactBlockCoordinates I J).symm T) ∈
      LieAlgebra.Symplectic.sp (I ⊕ J) ℂ := by
    apply (mem_skewAdjointMatricesSubmodule (Matrix.J (I ⊕ J) ℂ) _).mpr
    change ((quaternionicCompactBlockCoordinates I J).symm T).transpose *
        Matrix.J (I ⊕ J) ℂ =
      Matrix.J (I ⊕ J) ℂ * (-((quaternionicCompactBlockCoordinates I J).symm T))
    apply (quaternionicCompactBlockCoordinates I J).injective
    simpa only [map_mul, map_neg, htranspose,
      quaternionicCompactBlockCoordinates_J, AlgEquiv.apply_symm_apply] using hT
  refine ⟨(quaternionicCompactBlockCoordinates I J).symm Q,
    (quaternionicCompactBlockCoordinates I J).symm T, ?_, hcompact,
    (quaternionicCompactBlockCoordinates I J).apply_symm_apply Q,
    (quaternionicCompactBlockCoordinates I J).apply_symm_apply T⟩
  apply (quaternionicCompactBlockCoordinates I J).injective
  simp only [map_add, AlgEquiv.apply_symm_apply]
  change E X = Matrix.fromBlocks A (B - B₀) 0 D + Matrix.fromBlocks 0 B₀ C 0
  rw [Matrix.fromBlocks_add]
  simp only [zero_add, add_zero, sub_add_cancel]
  exact (Matrix.fromBlocks_toBlocks (E X)).symm

/-- A symplectic self-adjoint matrix is the sum of the specified
upper-block matrix and an element of the original symplectic Lie algebra.
The diagonal blocks and twice the upper-right block determine the first
summand. Both summands are constructed in the original coordinates. -/
theorem symplecticSelfAdjoint_upper_compact_decomposition
    (Y : Matrix Idx Idx ℂ)
    (hY : Y.transpose * Matrix.J (I ⊕ J) ℂ = Matrix.J (I ⊕ J) ℂ * Y) :
    ∃ P K : Matrix Idx Idx ℂ,
      Y = P + K ∧ K ∈ LieAlgebra.Symplectic.sp (I ⊕ J) ℂ ∧
        (E Y).toBlocks₁₁.transpose * Matrix.J I ℂ = Matrix.J I ℂ * (E Y).toBlocks₁₁ ∧
        (E Y).toBlocks₂₂.transpose * Matrix.J J ℂ = Matrix.J J ℂ * (E Y).toBlocks₂₂ ∧
        E P = Matrix.fromBlocks (E Y).toBlocks₁₁ (2 • (E Y).toBlocks₁₂)
          0 (E Y).toBlocks₂₂ := by
  let A := (E Y).toBlocks₁₁
  let B := (E Y).toBlocks₁₂
  let C := (E Y).toBlocks₂₁
  let D := (E Y).toBlocks₂₂
  have htranspose (X : Matrix Idx Idx ℂ) : E X.transpose = (E X).transpose := rfl
  have hE : (E Y).transpose * G = G * E Y := by
    have h := congrArg E hY
    simpa only [map_mul, htranspose, quaternionicCompactBlockCoordinates_J] using h
  have hblocks : (Matrix.fromBlocks A B C D).transpose * G =
      G * Matrix.fromBlocks A B C D := by
    simpa only [A, B, C, D, Matrix.fromBlocks_toBlocks] using hE
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.fromBlocks_inj] at hblocks
  obtain ⟨hA, hB, hC, hD⟩ := hblocks
  have hCB : Matrix.J I ℂ * (C.transpose * Matrix.J J ℂ) = -B := by
    rw [hB, ← Matrix.mul_assoc, Matrix.J_squared, Matrix.neg_mul, Matrix.one_mul]
  dsimp only [B, C] at hCB
  obtain ⟨P, K, hsum, hcompact, hP, _⟩ := symplectic_upper_compact_decomposition I J Y
  refine ⟨P, K, hsum, hcompact, hA, hD, ?_⟩
  simpa only [hCB, sub_neg_eq_add, two_smul] using hP

end ClassicalFPP.SectionFive
