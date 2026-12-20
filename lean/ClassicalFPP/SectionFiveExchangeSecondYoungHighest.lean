import ClassicalFPP.SectionFiveExchangeSecondYoung
import ClassicalFPP.SectionFiveExchangeTensorMultiplication

/-! Highest-weight equations for the prescribed two-row tensor, by the existing exchange vector. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
open SplitSymplecticEnd (linearPolynomial definingDerivation)
local notation "Pol" => MvPolynomial ExchangeIndex ℂ
local notation "Mat" => exchangeMatrix (Fin 2)
local notation "Vec" => (ExchangeIndex → ℂ)
local notation "Double" => (Pol ⊗[ℂ] Vec) ⊗[ℂ] Vec
private local instance doubleAddGroup : AddCommGroup Double := TensorProduct.addCommGroup
private local instance doubleModule : Module ℂ Double := TensorProduct.instModule
local notation "pₓ" => (X (Sum.inl 1) : Pol)
local notation "pₐ" => (X (Sum.inl 0) : Pol)

/-- The two-row tensor is obtained from the already proved exchange
vector by polynomial multiplication and the two original auxiliary axes. -/
theorem exchangeSecondYoungVector_tensor_expression (n : ℕ) :
    exchangeSecondYoungVector n =
      (exchangeTensorMultiplication pₓ (exchangeVector n)) ⊗ₜ[ℂ] exchangeA -
        (exchangeTensorMultiplication pₐ (exchangeVector n)) ⊗ₜ[ℂ] exchangeB := by
  simp only [exchangeVector, map_sub, exchangeTensorMultiplication_tmul,
    TensorProduct.sub_tmul, exchangeSecondYoungVector]
  rw [show pₓ * pₓ ^ (n + 1) = pₓ ^ (n + 2) by ring,
    show pₓ * (pₐ * pₓ ^ n) = pₓ ^ (n + 1) * pₐ by ring,
    show pₐ * pₓ ^ (n + 1) = pₓ ^ (n + 1) * pₐ by ring,
    show pₐ * (pₐ * pₓ ^ n) = pₓ ^ n * pₐ ^ 2 by ring]
  abel

/-- The established exchange-vector identity and polynomial Leibniz rule
supply all triangular highest-weight equations without another root calculation. -/
theorem exchangeSecondYoungVector_triangular (M : Mat) (u v c : ℂ)
    (ha : M *ᵥ exchangeA = v • exchangeA + c • exchangeB)
    (hb : M *ᵥ exchangeB = u • exchangeB) (n : ℕ) :
    ⁅M, exchangeSecondYoungVector n⁆ =
      (((n : ℂ) + 2) * u + 2 * v) • exchangeSecondYoungVector n := by
  let cwt : ℂ := v + ((n : ℂ) + 1) * u
  have hw : ⁅M, exchangeVector n⁆ = cwt • exchangeVector n := by
    simpa only [cwt, Nat.cast_add, Nat.cast_one] using exchangeVector_triangular M v u c ha hb n
  have hx : definingDerivation M pₓ = u • pₓ := by
    rw [SplitSymplecticEnd.definingDerivation_X]
    change linearPolynomial (M *ᵥ exchangeB) = _
    rw [hb, map_smul]
    simp only [exchangeB, SplitSymplecticEnd.linearPolynomial_basis]
  have hq : definingDerivation M pₐ = v • pₐ + c • pₓ := by
    rw [SplitSymplecticEnd.definingDerivation_X]
    change linearPolynomial (M *ᵥ exchangeA) = _
    rw [ha, map_add, map_smul, map_smul]
    simp only [exchangeA, exchangeB, SplitSymplecticEnd.linearPolynomial_basis]
  have hxp : ⁅M, exchangeTensorMultiplication pₓ (exchangeVector n)⁆ =
      (u + cwt) • exchangeTensorMultiplication pₓ (exchangeVector n) := by
    rw [exchangeTensorMultiplication_equivariant, hx, hw]
    simp only [map_smul, LinearMap.smul_apply]
    module
  have hqp : ⁅M, exchangeTensorMultiplication pₐ (exchangeVector n)⁆ =
      (v + cwt) • exchangeTensorMultiplication pₐ (exchangeVector n) +
        c • exchangeTensorMultiplication pₓ (exchangeVector n) := by
    rw [exchangeTensorMultiplication_equivariant, hq, hw]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    module
  rw [exchangeSecondYoungVector_tensor_expression]
  simp only [lie_sub,
    TensorProduct.LieModule.lie_tmul_right, Matrix.lie_apply, hxp, hqp, ha, hb,
    TensorProduct.tmul_add, TensorProduct.add_tmul,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
  module

theorem exchangeSecondYoungVector_cartan (n : ℕ) (u v : ℂ) :
    ⁅exchangeH u v, exchangeSecondYoungVector n⁆ =
      (((n : ℂ) + 2) * u + 2 * v) • exchangeSecondYoungVector n := by
  change ⁅exchangeCartan u v, exchangeSecondYoungVector n⁆ = _
  have ha : exchangeCartan u v *ᵥ exchangeA = v • exchangeA + (0 : ℂ) • exchangeB := by
    simpa only [zero_smul, add_zero] using (exchangeCartan_vectors u v).1
  exact exchangeSecondYoungVector_triangular (exchangeCartan u v) u v 0 ha
    (exchangeCartan_vectors u v).2 n

theorem exchangeSecondYoungVector_positive (n : ℕ) (i : Fin 4) :
    ⁅exchangeE i, exchangeSecondYoungVector n⁆ = 0 := by
  change ⁅exchangePositiveRoot i, exchangeSecondYoungVector n⁆ = 0
  have ha : exchangePositiveRoot i *ᵥ exchangeA = (0 : ℂ) • exchangeA +
      (if i = 0 then 1 else 0 : ℂ) • exchangeB := by
    simpa only [zero_smul, zero_add] using (exchangePositiveRoot_vectors i).1
  have hb : exchangePositiveRoot i *ᵥ exchangeB = (0 : ℂ) • exchangeB := by
    simpa only [zero_smul] using (exchangePositiveRoot_vectors i).2
  simpa only [mul_zero, add_zero, zero_smul] using
    exchangeSecondYoungVector_triangular (exchangePositiveRoot i) 0 0
      (if i = 0 then 1 else 0) ha hb n

end ClassicalFPP.SectionFive
