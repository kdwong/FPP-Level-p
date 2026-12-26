import ClassicalFPP.SectionFiveExchangeAlternation
import ClassicalFPP.SectionFiveExchangeTensorMultiplication

/-! The invariant insertion and the splitting of symplectic contraction. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct BigOperators Matrix

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
local notation "P" => MvPolynomial ExchangeIndex ℂ
local notation "V" => ExchangeIndex → ℂ

def exchangeInvariantInsertionLinear : P →ₗ[ℂ] P ⊗[ℂ] V :=
  (LinearMap.applyₗ (R := ℂ) exchangeInvariantTensor).comp exchangeTensorMultiplication

def exchangeInvariantInsertion : P →ₗ⁅ℂ, exchangeLie⁆ P ⊗[ℂ] V where
  __ := exchangeInvariantInsertionLinear
  map_lie' {M} {p} := by
    change exchangeTensorMultiplication (SplitSymplecticEnd.definingDerivation M.val p)
      exchangeInvariantTensor = ⁅M.val, exchangeTensorMultiplication p exchangeInvariantTensor⁆
    have h := exchangeTensorMultiplication_equivariant M.val p exchangeInvariantTensor
    rw [show ⁅M.val, exchangeInvariantTensor⁆ = 0 from exchangeInvariantTensor_lie M,
      map_zero, add_zero] at h
    exact h.symm

@[simp] theorem exchangeInvariantInsertion_apply (p : P) :
    exchangeInvariantInsertion p = exchangeTensorMultiplication p exchangeInvariantTensor := rfl

theorem exchangeInvariantTensor_symmetrization : exchangeSymmetrization exchangeInvariantTensor = 0 := by
  rw [exchangeInvariantTensor, exchangeMatrixTensor_symmetrization]
  apply exchange_quadratic_skew
  simp [Matrix.transpose_neg, Matrix.J_transpose]

theorem exchangeInvariantInsertion_symmetrization (p : P) :
    exchangeSymmetrization (exchangeInvariantInsertion p) = 0 := by
  rw [exchangeInvariantInsertion_apply, exchangeTensorMultiplication_symmetrization,
    exchangeInvariantTensor_symmetrization, mul_zero]

theorem exchangeInvariantInsertion_contraction (p : P) :
    exchangeContraction (exchangeSymplecticForm (Fin 2)) (exchangeInvariantInsertion p) =
      exchangeEuler p + (4 : ℂ) • p := by
  rw [exchangeInvariantInsertion_apply, exchangeInvariantTensor, exchangeMatrixTensor_sum]
  simp only [map_sum, exchangeTensorMultiplication_tmul, exchangeContraction_tmul]
  norm_num [exchange_linearPolynomial_eq, Matrix.J, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks, Matrix.one_apply, Pi.single_apply,
    exchangeDirectionalDerivation_symplectic, Derivation.add_apply, Derivation.sub_apply,
    Derivation.smul_apply, smul_eq_mul, pderiv_mul, pderiv_C_mul, pderiv_X,
    exchangeEuler_apply, smul_eq_C_mul, map_ofNat, Sum.inl_ne_inr, Sum.inr_ne_inl]; ring

theorem exchangeInvariantInsertion_contraction_homogeneous {d : ℕ} (p : P) (hp : p.IsHomogeneous d) :
    exchangeContraction (exchangeSymplecticForm (Fin 2)) (exchangeInvariantInsertion p) =
      ((d : ℂ) + 4) • p := by
  rw [exchangeInvariantInsertion_contraction, exchangeEuler_apply]
  have he : (∑ i, X i * pderiv i p) = (d : ℂ) • p := by
    simpa only [Nat.cast_smul_eq_nsmul] using hp.sum_X_mul_pderiv
  rw [he, add_smul]

theorem exchangeInvariantTensor_degree :
    ∃ u : exchangePolynomialDegree (J := ExchangeIndex) 1 ⊗[ℂ] V,
      exchangeDegreeTensorInclusion 1 u = exchangeInvariantTensor :=
  exchangeMatrixTensor_degree (-Matrix.J (Fin 2) ℂ)

theorem exchangeInvariantInsertion_degree {d : ℕ} (p : P) (hp : p.IsHomogeneous d) :
    ∃ u : exchangePolynomialDegree (J := ExchangeIndex) (d + 1) ⊗[ℂ] V,
      exchangeDegreeTensorInclusion (d + 1) u = exchangeInvariantInsertion p := by
  obtain ⟨j, hj⟩ := exchangeInvariantTensor_degree
  obtain ⟨u, hu⟩ := exchangeTensorMultiplication_degree p hp j
  rw [hj] at hu
  exact ⟨u, hu⟩

end ClassicalFPP.SectionFive
