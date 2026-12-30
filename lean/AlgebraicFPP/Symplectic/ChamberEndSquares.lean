import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberEndBracket

/-! The eigenvalues of the square of the split adjoint action on the end factor. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : ℕ}

theorem hEndSplitBracketE (k : Fin (1 + m)) :
    ⁅(endSplit m), (endNoncompactSlice m) endNegativeE ((endPositiveE m) k)⁆ =
      (endCompactProductInclusion m) ((endUpperBracket m) k,
        if k = 0 then -minusculeLongRoot (0 : Fin 1) else 0) := by
  apply hEndBlockMatrix_injective
  rw [hEndBlockMatrix_lie, hEndBlockMatrix_compact]
  simp only [hEndSplitBasis, map_add, hEndSliceEF, hEndSliceFE, hEndSliceEE, Matrix.fromBlocks_add]
  by_cases hk : k = 0
  · subst k
    simp only [if_pos rfl, zero_add, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne, Sum.inl_ne_inr, Sum.inr_ne_inl, mul_one, neg_zero,
      sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [endUpperBracket, minusculeLongRoot, SectionFour.symplecticUpper, SectionFour.symmetricRoot,
        Matrix.fromBlocks, Matrix.single_apply, eq_comm] <;> ring
  · simp (disch := simp [hk, Ne.symm hk]) only [if_neg hk, zero_add, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne, Sum.inl_ne_inr, Sum.inr_ne_inl, Sum.inl.injEq,
      Sum.inr.injEq, hk, Ne.symm hk, mul_one, neg_zero, sub_eq_add_neg,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [endUpperBracket, SectionFour.symplecticUpper, SectionFour.symmetricRoot,
        Matrix.fromBlocks, Matrix.single_apply, eq_comm] <;> ring

theorem hEndSplitBracketF (k : Fin (1 + m)) :
    ⁅(endSplit m), (endNoncompactSlice m) endNegativeE ((endPositiveF m) k)⁆ =
      (endCompactProductInclusion m) ((endDiagonalBracket m) k, if k = 0 then -endNegativeH else 0) := by
  apply hEndBlockMatrix_injective
  rw [hEndBlockMatrix_lie, hEndBlockMatrix_compact]
  simp only [hEndSplitBasis, map_add, hEndSliceEF, hEndSliceFE, Matrix.fromBlocks_add]
  by_cases hk : k = 0
  · subst k
    simp only [if_pos rfl, zero_add, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne, Sum.inl_ne_inr, Sum.inr_ne_inl, mul_one, neg_zero,
      sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [endDiagonalBracket, endNegativeH, minusculeDifferenceRoot, minusculeDiagonal,
        SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
        Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply, eq_comm, Fin.eq_zero] <;> ring
  · simp (disch := simp [hk, Ne.symm hk]) only [if_neg hk, zero_add, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne, Sum.inl_ne_inr, Sum.inr_ne_inl, Sum.inl.injEq,
      Sum.inr.injEq, hk, Ne.symm hk, mul_one, neg_zero, sub_eq_add_neg,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [endDiagonalBracket, minusculeDifferenceRoot, SectionFour.symplecticLevi,
        SectionFour.symplecticLeviMatrix, Matrix.fromBlocks, Matrix.single_apply, eq_comm] <;> ring

theorem hEndUpperE (k : Fin (1 + m)) :
    minusculeDefiningLieHom ((endUpperBracket m) k) ((endPositiveE m) 0) = 0 := by
  change ((endUpperBracket m) k).val.mulVec (Pi.single (Sum.inl 0) 1) = 0
  rw [Matrix.mulVec_single_one]
  ext (j | j) <;> simp [endPositiveDefining, endPositiveIndex, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, endUpperBracket, SectionFour.symplecticUpper, Matrix.fromBlocks]
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem hEndUpperF (k : Fin (1 + m)) :
    minusculeDefiningLieHom ((endUpperBracket m) k) ((endPositiveF m) 0) =
      -((endPositiveE m) k + if k = 0 then (endPositiveE m) 0 else 0) := by
  change ((endUpperBracket m) k).val.mulVec (Pi.single (Sum.inr 0) 1) = _
  rw [Matrix.mulVec_single_one]
  by_cases hk : k = 0
  · subst k
    ext (j | j) <;> simp [endPositiveDefining, endPositiveIndex, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, endUpperBracket, endPositiveE, SectionFour.symplecticUpper,
      SectionFour.symmetricRoot, Matrix.fromBlocks, Matrix.single_apply, Pi.single_apply, eq_comm]
  · ext (j | j) <;> simp [endPositiveDefining, endPositiveIndex, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, hk, endUpperBracket, endPositiveE, SectionFour.symplecticUpper,
      SectionFour.symmetricRoot, Matrix.fromBlocks, Matrix.single_apply, Pi.single_apply, eq_comm]
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem hEndUpperFk (k : Fin (1 + m)) :
    minusculeDefiningLieHom ((endUpperBracket m) k) ((endPositiveF m) k) =
      -((endPositiveE m) 0 + if k = 0 then (endPositiveE m) 0 else 0) := by
  change ((endUpperBracket m) k).val.mulVec (Pi.single (Sum.inr k) 1) = _
  rw [Matrix.mulVec_single_one]
  by_cases hk : k = 0
  · subst k
    have h := hEndUpperF (m := m) 0
    change ((endUpperBracket m) 0).val.mulVec (Pi.single (Sum.inr 0) 1) = _ at h
    rw [Matrix.mulVec_single_one] at h
    exact h
  · ext (j | j) <;> simp [endPositiveDefining, endPositiveIndex, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, hk, endUpperBracket, endPositiveE, SectionFour.symplecticUpper,
      SectionFour.symmetricRoot, Matrix.fromBlocks, Matrix.single_apply, Pi.single_apply, eq_comm]
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem hEndDiagonalE (k : Fin (1 + m)) :
    minusculeDefiningLieHom ((endDiagonalBracket m) k) ((endPositiveE m) 0) =
      if k = 0 then (endPositiveE m) 0 else 0 := by
  change ((endDiagonalBracket m) k).val.mulVec (Pi.single (Sum.inl 0) 1) = _
  rw [Matrix.mulVec_single_one]
  by_cases hk : k = 0
  · subst k
    ext (j | j) <;> simp [endPositiveDefining, endPositiveIndex, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, endDiagonalBracket, endPositiveE, minusculeDifferenceRoot,
      SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
      Matrix.single_apply, Pi.single_apply, eq_comm]
  · ext (j | j) <;> simp [endPositiveDefining, endPositiveIndex, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, hk, endDiagonalBracket, minusculeDifferenceRoot,
      SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
      Matrix.single_apply, eq_comm]
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem hEndDiagonalF (k : Fin (1 + m)) :
    minusculeDefiningLieHom ((endDiagonalBracket m) k) ((endPositiveF m) 0) = -(endPositiveF m) k := by
  change ((endDiagonalBracket m) k).val.mulVec (Pi.single (Sum.inr 0) 1) = _
  rw [Matrix.mulVec_single_one]
  ext (j | j) <;> simp [endPositiveDefining, endPositiveIndex, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, endDiagonalBracket, endPositiveF, minusculeDifferenceRoot,
    SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
    Matrix.single_apply, Pi.single_apply, eq_comm]
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem hEndDiagonalEk (k : Fin (1 + m)) :
    minusculeDefiningLieHom ((endDiagonalBracket m) k) ((endPositiveE m) k) = (endPositiveE m) 0 := by
  change ((endDiagonalBracket m) k).val.mulVec (Pi.single (Sum.inl k) 1) = _
  rw [Matrix.mulVec_single_one]
  ext (j | j) <;> simp [endPositiveDefining, endPositiveIndex, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, endDiagonalBracket, endPositiveE, minusculeDifferenceRoot,
    SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
    Matrix.single_apply, Pi.single_apply, eq_comm]

theorem hEndNegativeLongE :
    minusculeDefiningLieHom (-minusculeLongRoot 0) endNegativeE = 0 := by
  change (-minusculeLongRoot 0 : LieAlgebra.Symplectic.sp (Fin 1) ℂ).val.mulVec
    (Pi.single (Sum.inl 0) 1) = 0
  rw [Matrix.mulVec_single_one]
  ext (j | j) <;> simp [minusculeLongRoot, SectionFour.symplecticUpper, Matrix.fromBlocks]

theorem hEndNegativeLongF :
    minusculeDefiningLieHom (-minusculeLongRoot 0) endNegativeF = (-2 : ℂ) • endNegativeE := by
  change (-minusculeLongRoot 0 : LieAlgebra.Symplectic.sp (Fin 1) ℂ).val.mulVec
    (Pi.single (Sum.inr 0) 1) = _
  rw [Matrix.mulVec_single_one]
  ext (j | j) <;> fin_cases j <;> norm_num [endNegativeE, minusculeLongRoot,
    SectionFour.symplecticUpper, SectionFour.symmetricRoot, Matrix.fromBlocks, Matrix.single_apply, Pi.single_apply] <;> decide

theorem hEndNegativeHE :
    minusculeDefiningLieHom (-endNegativeH) endNegativeE = -endNegativeE := by
  change (-endNegativeH).val.mulVec (Pi.single (Sum.inl 0) 1) = _
  rw [Matrix.mulVec_single_one]
  ext (j | j) <;> fin_cases j <;> simp [endNegativeH, endNegativeE, minusculeDiagonal,
    SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
    Matrix.diagonal_apply, Pi.single_apply]

theorem hEndNegativeHF :
    minusculeDefiningLieHom (-endNegativeH) endNegativeF = endNegativeF := by
  change (-endNegativeH).val.mulVec (Pi.single (Sum.inr 0) 1) = _
  rw [Matrix.mulVec_single_one]
  ext (j | j) <;> fin_cases j <;> simp [endNegativeH, endNegativeF, minusculeDiagonal,
    SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
    Matrix.diagonal_apply, Pi.single_apply]

theorem hEndSlice_smul_left (c : ℂ) (v : (endPositiveDefining m)) (w : Fin 1 ⊕ Fin 1 → ℂ) :
    (endNoncompactSlice m) (c • w) v = c • (endNoncompactSlice m) w v := by
  change (endNoncompactTensor m) (v ⊗ₜ[ℂ] (c • w)) = _
  rw [TensorProduct.tmul_smul, map_smul] <;> rfl

theorem hEndSlice_zero_left (v : (endPositiveDefining m)) :
    (endNoncompactSlice m) 0 v = 0 := by
  change (endNoncompactTensor m) (v ⊗ₜ[ℂ] 0) = 0
  rw [TensorProduct.tmul_zero, map_zero]

theorem hEndBracketCompactSplit (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
    (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
    ⁅(endSplit m), (endCompactProductInclusion m) (X, Y)⁆ =
      -((endNoncompactSlice m) endNegativeF (minusculeDefiningLieHom X ((endPositiveE m) 0)) +
        (endNoncompactSlice m) (minusculeDefiningLieHom Y endNegativeF) ((endPositiveE m) 0) +
        ((endNoncompactSlice m) endNegativeE (minusculeDefiningLieHom X ((endPositiveF m) 0)) +
          (endNoncompactSlice m) (minusculeDefiningLieHom Y endNegativeE) ((endPositiveF m) 0))) := by
  rw [← lie_skew, hEndSplitBasis, lie_add, hEndNoncompactBracket, hEndNoncompactBracket]

theorem hEndSplitSquareEResidual (k : Fin (1 + m)) (hk : k ≠ 0) :
    ⁅(endSplit m), ⁅(endSplit m), (endNoncompactSlice m) endNegativeE ((endPositiveE m) k)⁆⁆ =
      (endNoncompactSlice m) endNegativeE ((endPositiveE m) k) := by
  rw [hEndSplitBracketE, if_neg hk, hEndBracketCompactSplit, hEndUpperE, hEndUpperF, if_neg hk]
  simp only [map_zero, LinearMap.zero_apply, hEndSlice_zero_left, add_zero, zero_add, map_neg, neg_neg]

theorem hEndSplitSquareFResidual (k : Fin (1 + m)) (hk : k ≠ 0) :
    ⁅(endSplit m), ⁅(endSplit m), (endNoncompactSlice m) endNegativeE ((endPositiveF m) k)⁆⁆ =
      (endNoncompactSlice m) endNegativeE ((endPositiveF m) k) := by
  rw [hEndSplitBracketF, if_neg hk, hEndBracketCompactSplit, hEndDiagonalE, if_neg hk, hEndDiagonalF]
  simp only [map_zero, LinearMap.zero_apply, hEndSlice_zero_left, add_zero, zero_add, map_neg, neg_neg]

theorem hEndSplitSquareEFirst :
    ⁅(endSplit m), ⁅(endSplit m), (endNoncompactSlice m) endNegativeE ((endPositiveE m) 0)⁆⁆ =
      (2 : ℂ) ^ 2 • (endNoncompactSlice m) endNegativeE ((endPositiveE m) 0) := by
  rw [hEndSplitBracketE, if_pos rfl, hEndBracketCompactSplit, hEndUpperE, hEndUpperF,
    if_pos rfl, hEndNegativeLongE, hEndNegativeLongF]
  simp only [map_zero, hEndSlice_zero_left, map_neg, map_add, hEndSlice_smul_left, add_zero, zero_add]
  module

abbrev endFirstFTraceFree (m : ℕ) := (endNoncompactSlice m) endNegativeE ((endPositiveF m) 0) - (1 / 2 : ℂ) • (endSplit m)
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem hEndFirstFTraceFreeBracket : ⁅(endSplit m), (endFirstFTraceFree m)⁆ =
    (endCompactProductInclusion m) ((endDiagonalBracket m) 0, -endNegativeH) := by
  dsimp only [endFirstFTraceFree]
  have hsub {V : Type} [LieRing V] [LieAlgebra ℂ V] (A B : V) :
      ⁅A, B - (1 / 2 : ℂ) • A⁆ = ⁅A, B⁆ := by
    rw [lie_sub, LieAlgebra.lie_smul, lie_self, smul_zero, sub_zero]
  exact (hsub (endSplit m) ((endNoncompactSlice m) endNegativeE ((endPositiveF m) 0))).trans
    ((hEndSplitBracketF 0).trans (congrArg
      (fun Y ↦ (endCompactProductInclusion m) ((endDiagonalBracket m) 0, Y))
      (if_pos (rfl : (0 : Fin (1 + m)) = 0))))

theorem hEndSplitSquareFFirst :
    ⁅(endSplit m), ⁅(endSplit m), (endFirstFTraceFree m)⁆⁆ = (2 : ℂ) ^ 2 • (endFirstFTraceFree m) := by
  rw [hEndFirstFTraceFreeBracket, hEndBracketCompactSplit, hEndDiagonalE, if_pos rfl,
    hEndDiagonalF, hEndNegativeHE, hEndNegativeHF]
  have hneg (v : (endPositiveDefining m)) : (endNoncompactSlice m) (-endNegativeE) v =
      -(endNoncompactSlice m) endNegativeE v := by
    simpa only [neg_one_smul] using hEndSlice_smul_left (-1) v endNegativeE
  simp only [endFirstFTraceFree, hEndSplitBasis, hneg, map_neg]
  module

end ClassicalFPP.SectionFive.Chamber
