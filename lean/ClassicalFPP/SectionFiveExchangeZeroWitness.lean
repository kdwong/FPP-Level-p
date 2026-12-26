import ClassicalFPP.SectionFiveExchangeZeroFinite
import ClassicalFPP.SectionFiveExchangeFiniteWitness

/-! A nonzero alternating-tensor exchange in every nonnegative degree. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct BigOperators Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
local notation "P" => MvPolynomial ExchangeIndex ℂ
local notation "V" => ExchangeIndex → ℂ
local notation "S" => exchangePolynomialDegree (J := ExchangeIndex)
local notation "e" => TensorProduct.piScalarRight ℂ ℂ P ExchangeIndex

theorem exchangeMatrixTensor_single (a b : ExchangeIndex) :
    exchangeMatrixTensor (single a b 1) = (X a : P) ⊗ₜ[ℂ] Pi.single b 1 := by
  apply (e).injective
  funext i
  change exchangeCoordinate i (exchangeMatrixTensor (single a b 1)) =
    exchangeCoordinate i ((X a : P) ⊗ₜ[ℂ] Pi.single b 1)
  rw [exchangeMatrixTensor_coordinate, exchangeCoordinate_tmul]
  simp only [Matrix.single_mulVec_eq, one_mul, map_smul, SplitSymplecticEnd.linearPolynomial_basis]
  simp [Pi.single_apply, eq_comm]

def exchangeZeroHighestMatrix : exchangeMatrix (Fin 2) :=
  (single (.inl 1) (.inl 0) 1 - single (.inl 0) (.inl 1) 1) * Matrix.J (Fin 2) ℂ

theorem exchangeZeroHighestMatrix_mem : exchangeZeroHighestMatrix ∈ exchangeNoncompact (Fin 2) := by
  constructor
  · apply (mem_selfAdjointMatricesSubmodule (Matrix.J (Fin 2) ℂ) _).mpr
    change exchangeZeroHighestMatrix.transpose * Matrix.J (Fin 2) ℂ =
      Matrix.J (Fin 2) ℂ * exchangeZeroHighestMatrix
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [exchangeZeroHighestMatrix, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Matrix.single, Matrix.fromBlocks, Matrix.one_apply,
        Sum.inl_ne_inr, Sum.inr_ne_inl]
  · change exchangeZeroHighestMatrix.trace = 0
    norm_num [exchangeZeroHighestMatrix, Matrix.trace, Matrix.diag, Matrix.J, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.single, Matrix.fromBlocks,
      Matrix.one_apply, Sum.inl_ne_inr, Sum.inr_ne_inl]

theorem exchangeZeroHighest_bivector : exchangeBivector exchangeZeroHighestMatrix = exchangeVector 0 := by
  have he : -exchangeZeroHighestMatrix * Matrix.J (Fin 2) ℂ =
      single (.inl 1) (.inl 0) 1 - single (.inl 0) (.inl 1) 1 := by
    rw [exchangeZeroHighestMatrix, Matrix.neg_mul, Matrix.mul_assoc, Matrix.J_squared,
      Matrix.mul_neg, Matrix.mul_one, neg_neg]
  change exchangeMatrixTensor (-exchangeZeroHighestMatrix * Matrix.J (Fin 2) ℂ) = _
  rw [he, map_sub, exchangeMatrixTensor_single, exchangeMatrixTensor_single]
  simp [exchangeVector, exchangeA, exchangeB]

def exchangeZeroDetector (d : ℕ) : exchangeNoncompact (Fin 2) ⊗[ℂ] S d :=
  (⟨exchangeZeroHighestMatrix, exchangeZeroHighestMatrix_mem⟩ : exchangeNoncompact (Fin 2)) ⊗ₜ[ℂ]
    (⟨(X (Sum.inl 1) : P) ^ d, isHomogeneous_X_pow _ _⟩ : S d)

theorem exchangeCartanProduct_detector (d : ℕ) :
    exchangeCartanProduct d (exchangeZeroDetector d) = exchangeVector d := by
  rw [exchangeZeroDetector, exchangeCartanProduct_tmul]
  change exchangeTensorMultiplication ((X (Sum.inl 1) : P) ^ d)
    (exchangeBivector exchangeZeroHighestMatrix) = _
  rw [exchangeZeroHighest_bivector]
  simp only [exchangeVector, map_sub, exchangeTensorMultiplication_tmul,
    pow_zero, mul_one, pow_succ]
  congr 1 <;> congr 1 <;> ring

theorem exchangeZeroTransitionRaw_detector (d : ℕ) :
    exchangeZeroTransitionRaw d (exchangeZeroDetector d) = exchangeVector d := by
  change exchangeHookProjection d (exchangeCartanProduct d (exchangeZeroDetector d)) = _
  rw [exchangeCartanProduct_detector, exchangeHookProjection_fixed d _ (exchangeVector_contraction d)]

theorem exchangeZeroTransition_detector (d : ℕ) :
    (exchangeZeroTransition d (exchangeZeroDetector d)).val = exchangeVectorFinite d := by
  apply exchangeDegreeTensorInclusion_injective (d + 1)
  rw [exchangeZeroTransition_inclusion, exchangeZeroTransitionRaw_detector, exchangeVectorFinite_inclusion]

theorem exchangeVector_ne_zero (d : ℕ) : exchangeVector d ≠ 0 := by
  intro h
  apply exchangeTransition_detects d
  have hz : (⟨exchangeVector d, exchangeVector_mem d⟩ : exchangeHook (Fin 2)) = 0 := Subtype.ext h
  rw [hz, TensorProduct.tmul_zero, map_zero]

theorem exchangeZeroTransition_ne_zero (d : ℕ) : exchangeZeroTransition d ≠ 0 := by
  intro h
  apply exchangeVector_ne_zero d
  have he := exchangeZeroTransition_detector d
  have hz : (exchangeZeroTransition d (exchangeZeroDetector d)).val = 0 := by rw [h]; rfl
  rw [hz] at he
  have hi := congrArg (exchangeDegreeTensorInclusion (d + 1)) he
  simpa only [map_zero, exchangeVectorFinite_inclusion] using hi.symm

end ClassicalFPP.SectionFive
