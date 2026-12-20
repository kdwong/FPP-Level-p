import ClassicalFPP.SectionFiveExchangeSymplectic

/-! The nonzero exchange vector for the weight-one line in Proposition 5.3. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct BigOperators Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

abbrev ExchangeIndex := Fin 2 ⊕ Fin 2

local notation "P₄" => MvPolynomial ExchangeIndex ℂ

def exchangeA : ExchangeIndex → ℂ := Pi.single (.inl 0) 1
def exchangeB : ExchangeIndex → ℂ := Pi.single (.inl 1) 1

def exchangeDiagonal : exchangeMatrix (Fin 2) :=
  Matrix.diagonal fun i ↦ if i.elim id id = 0 then 1 else -1

theorem exchangeDiagonal_mem : exchangeDiagonal ∈ exchangeNoncompact (Fin 2) := by
  constructor
  · apply (mem_selfAdjointMatricesSubmodule (Matrix.J (Fin 2) ℂ) _).mpr
    change exchangeDiagonal.transpose * Matrix.J (Fin 2) ℂ = Matrix.J (Fin 2) ℂ * exchangeDiagonal
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      norm_num [exchangeDiagonal, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Matrix.diagonal, Matrix.fromBlocks, Matrix.one_apply]
  · change exchangeDiagonal.trace = 0
    norm_num [exchangeDiagonal, Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem exchangeDiagonal_single (i : ExchangeIndex) :
    exchangeDiagonal *ᵥ Pi.single i 1 =
      (if i.elim id id = 0 then (1 : ℂ) else -1) • Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst j
    simp [exchangeDiagonal, Matrix.mulVec_diagonal]
  · simp [exchangeDiagonal, Matrix.mulVec_diagonal, h]

theorem exchangeDiagonal_vectors :
    exchangeDiagonal *ᵥ exchangeA = exchangeA ∧ exchangeDiagonal *ᵥ exchangeB = -exchangeB := by
  constructor
  · simpa [exchangeA] using exchangeDiagonal_single (.inl 0)
  · simpa [exchangeB] using exchangeDiagonal_single (.inl 1)

/-- The tensor `a ⊗ b^(n+1) - b ⊗ ab^n`, with the polynomial factor written first. -/
def exchangeVector (n : ℕ) : MvPolynomial ExchangeIndex ℂ ⊗[ℂ] (ExchangeIndex → ℂ) :=
  (((X (.inl 1) : P₄) ^ (n + 1)) ⊗ₜ[ℂ] exchangeA) -
    (((X (.inl 0) : P₄) * X (.inl 1) ^ n) ⊗ₜ[ℂ] exchangeB)

theorem exchangeVector_symmetrization (n : ℕ) : exchangeSymmetrization (exchangeVector n) = 0 := by
  simp only [exchangeVector, map_sub, exchangeSymmetrization_tmul, exchangeA, exchangeB,
    SplitSymplecticEnd.linearPolynomial_basis]
  rw [pow_succ]
  ring

theorem exchangeVector_contraction (n : ℕ) :
    exchangeContraction (exchangeSymplecticForm (Fin 2)) (exchangeVector n) = 0 := by
  simp [exchangeVector, exchangeContraction_tmul, Derivation.leibniz, Derivation.leibniz_pow,
    exchangeSymplecticForm, exchangeA, exchangeB, Matrix.J]

theorem exchangeVector_mem (n : ℕ) : exchangeVector n ∈ exchangeHook (Fin 2) := by
  change exchangeSymmetrization (exchangeVector n) = 0 ∧
    exchangeContraction (exchangeSymplecticForm (Fin 2)) (exchangeVector n) = 0
  exact ⟨exchangeVector_symmetrization n, exchangeVector_contraction n⟩

theorem exchangeVector_modified (n : ℕ) :
    exchangeModification exchangeDiagonal (exchangeVector n) =
      2 * X (.inl 0) * X (.inl 1) ^ (n + 1) := by
  simp only [exchangeVector, map_sub, exchangeModification_tmul]
  rw [exchangeDiagonal_vectors.1, exchangeDiagonal_vectors.2]
  simp only [map_neg, exchangeA, exchangeB,
    SplitSymplecticEnd.linearPolynomial_basis]
  rw [pow_succ]
  ring

theorem exchangeTransition_detects (n : ℕ) :
    exchangeTransition (Fin 2)
      ((⟨exchangeDiagonal, exchangeDiagonal_mem⟩ : exchangeNoncompact (Fin 2)) ⊗ₜ[ℂ]
        (⟨exchangeVector n, exchangeVector_mem n⟩ : exchangeHook (Fin 2))) ≠ 0 := by
  change exchangeModification exchangeDiagonal (exchangeVector n) ≠ 0
  rw [exchangeVector_modified]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _))

end ClassicalFPP.SectionFive
