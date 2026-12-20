import ClassicalFPP.SectionFiveExchangeTensorCasimir

/-! Coordinates for the mixed symplectic Casimir. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct BigOperators Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
open SplitSymplecticEnd (linearPolynomial definingDerivation definingPolynomialAction)

local notation "P" => MvPolynomial ExchangeIndex ℂ
local notation "V" => ExchangeIndex → ℂ

def exchangeCoordinate (i : ExchangeIndex) : P ⊗[ℂ] V →ₗ[ℂ] P :=
  (LinearMap.proj i).comp (TensorProduct.piScalarRight ℂ ℂ P ExchangeIndex).toLinearMap

@[simp] theorem exchangeCoordinate_tmul (i : ExchangeIndex) (p : P) (v : V) :
    exchangeCoordinate i (p ⊗ₜ[ℂ] v) = v i • p := by
  simp [exchangeCoordinate, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]

def exchangeJVariable : ExchangeIndex → P
  | .inl i => -X (.inr i)
  | .inr i => X (.inl i)

theorem exchange_linearPolynomial_eq (v : V) :
    linearPolynomial v =
      C (v (.inl 0)) * X (.inl 0) + C (v (.inl 1)) * X (.inl 1) +
        (C (v (.inr 0)) * X (.inr 0) + C (v (.inr 1)) * X (.inr 1)) := by
  simp [SplitSymplecticEnd.linearPolynomial, Module.Basis.constr_apply_fintype,
    Pi.basisFun_equivFun, Fintype.sum_sum_type, Fin.sum_univ_two, smul_eq_C_mul]

theorem exchangeDirectionalDerivation_symplectic (v : V) :
    exchangeDirectionalDerivation (exchangeSymplecticForm (Fin 2)) v =
      (C (v (.inr 0)) : P) • pderiv (R := ℂ) (Sum.inl 0) +
        (C (v (.inr 1)) : P) • pderiv (R := ℂ) (Sum.inl 1) -
          ((C (v (.inl 0)) : P) • pderiv (R := ℂ) (Sum.inr 0) +
            (C (v (.inl 1)) : P) • pderiv (R := ℂ) (Sum.inr 1)) := by
  apply derivation_ext
  intro i
  rcases i with i | i <;> fin_cases i <;>
    simp [exchangeDirectionalDerivation_X, exchangeSymplecticForm, Matrix.toBilin'_apply',
      Matrix.J, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks, Matrix.one_apply, Pi.single_apply, smul_eq_mul]

end ClassicalFPP.SectionFive
