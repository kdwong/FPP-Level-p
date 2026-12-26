import ClassicalFPP.SectionFiveExchangeBivector
import ClassicalFPP.SectionFiveExchangeDegree

/-! Alternation of the symplectic matrix tensor. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct BigOperators Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
open SplitSymplecticEnd (linearPolynomial quadraticPolynomial)

local notation "P" => MvPolynomial ExchangeIndex ℂ
local notation "V" => ExchangeIndex → ℂ
local notation "Mat" => exchangeMatrix (Fin 2)
local notation "e" => TensorProduct.piScalarRight ℂ ℂ P ExchangeIndex

theorem exchange_linearPolynomial_sum (v : V) : linearPolynomial v = ∑ i, v i • (X i : P) := by
  simpa only [Fintype.sum_sum_type, Fin.sum_univ_two, smul_eq_C_mul] using exchange_linearPolynomial_eq v

theorem exchangeMatrixTensor_sum (A : Mat) :
    exchangeMatrixTensor A = ∑ i, linearPolynomial (A *ᵥ Pi.single i 1) ⊗ₜ[ℂ] Pi.single i 1 := by
  apply (e).injective
  funext j
  change exchangeCoordinate j (exchangeMatrixTensor A) =
    exchangeCoordinate j (∑ i, linearPolynomial (A *ᵥ Pi.single i 1) ⊗ₜ[ℂ] Pi.single i 1)
  rcases j with j | j <;> fin_cases j <;> simp

theorem exchangeMatrixTensor_symmetrization (A : Mat) :
    exchangeSymmetrization (exchangeMatrixTensor A) = quadraticPolynomial A := by
  have he (i : ExchangeIndex) : linearPolynomial (A *ᵥ Pi.single i 1) =
      ∑ j, C (A j i) * (X j : P) := by
    rw [exchange_linearPolynomial_sum]
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, smul_eq_C_mul]
  rw [exchangeMatrixTensor_sum, map_sum]
  simp only [exchangeSymmetrization_tmul, SplitSymplecticEnd.linearPolynomial_basis,
    he, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

theorem exchangeMatrixTensor_degree (A : Mat) :
    ∃ u : exchangePolynomialDegree (J := ExchangeIndex) 1 ⊗[ℂ] V,
      exchangeDegreeTensorInclusion 1 u = exchangeMatrixTensor A := by
  refine ⟨∑ i, (⟨linearPolynomial (A *ᵥ Pi.single i 1),
    SplitSymplecticEnd.linearPolynomial_homogeneous _⟩ : exchangePolynomialDegree 1) ⊗ₜ[ℂ] Pi.single i 1, ?_⟩
  rw [exchangeMatrixTensor_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rfl

theorem exchange_quadratic_transpose (A : Mat) : quadraticPolynomial A.transpose = quadraticPolynomial A := by
  unfold quadraticPolynomial
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.transpose_apply]
  ring

theorem exchange_quadratic_skew (A : Mat) (hA : A.transpose = -A) : quadraticPolynomial A = 0 := by
  have hn : quadraticPolynomial (-A) = -quadraticPolynomial A := by
    simp [quadraticPolynomial, Matrix.neg_apply, map_neg, Finset.sum_neg_distrib]
    abel
  have he : quadraticPolynomial A = -quadraticPolynomial A := by
    calc
      _ = quadraticPolynomial A.transpose := (exchange_quadratic_transpose A).symm
      _ = quadraticPolynomial (-A) := congrArg quadraticPolynomial hA
      _ = _ := hn
  have h₂ : (2 : ℂ) • quadraticPolynomial A = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp he
  exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)

def exchangeBivector : Mat →ₗ[ℂ] P ⊗[ℂ] V where
  toFun D := exchangeMatrixTensor (-D * Matrix.J (Fin 2) ℂ)
  map_add' D E := by simp [Matrix.add_mul, map_add]; abel
  map_smul' c D := by simp [← smul_neg]

theorem exchangeBivector_equivariant (M : exchangeLie) (D : Mat) :
    ⁅M, exchangeBivector D⁆ = exchangeBivector ⁅M.val, D⁆ := by
  have hMJ : Matrix.J (Fin 2) ℂ * M.val.transpose = -(M.val * Matrix.J (Fin 2) ℂ) :=
    eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans (exchangeSymplectic_inverse_form M))
  change ⁅M.val, exchangeMatrixTensor (-D * Matrix.J (Fin 2) ℂ)⁆ =
    exchangeMatrixTensor (-(M.val * D - D * M.val) * Matrix.J (Fin 2) ℂ)
  rw [exchangeMatrixTensor_lie]
  congr 1
  calc
    _ = -(M.val * D * Matrix.J (Fin 2) ℂ) - D * (Matrix.J (Fin 2) ℂ * M.val.transpose) := by noncomm_ring
    _ = _ := by rw [hMJ]; noncomm_ring

theorem exchangeSelfAdjoint_inverse_form (D : exchangeNoncompact (Fin 2)) :
    Matrix.J (Fin 2) ℂ * D.val.transpose = D.val * Matrix.J (Fin 2) ℂ := by
  have hs := (mem_selfAdjointMatricesSubmodule (Matrix.J (Fin 2) ℂ) D.val).mp D.property.1
  change D.val.transpose * Matrix.J (Fin 2) ℂ = Matrix.J (Fin 2) ℂ * D.val at hs
  have ht := congrArg (fun A : Mat ↦ A * Matrix.J (Fin 2) ℂ) hs
  simp only [Matrix.mul_assoc, Matrix.J_squared, Matrix.mul_neg, Matrix.mul_one] at ht
  have he : D.val.transpose = -(Matrix.J (Fin 2) ℂ * (D.val * Matrix.J (Fin 2) ℂ)) := by
    simpa only [neg_neg] using congrArg Neg.neg ht
  rw [he, Matrix.mul_neg, ← Matrix.mul_assoc (Matrix.J (Fin 2) ℂ) (Matrix.J (Fin 2) ℂ),
    Matrix.J_squared, Matrix.neg_mul, Matrix.one_mul, neg_neg]

theorem exchangeBivector_symmetrization (D : exchangeNoncompact (Fin 2)) :
    exchangeSymmetrization (exchangeBivector D.val) = 0 := by
  change exchangeSymmetrization (exchangeMatrixTensor (-D.val * Matrix.J (Fin 2) ℂ)) = 0
  rw [exchangeMatrixTensor_symmetrization]
  apply exchange_quadratic_skew
  simp only [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.J_transpose,
    Matrix.neg_mul, neg_neg]
  exact exchangeSelfAdjoint_inverse_form D

end ClassicalFPP.SectionFive
