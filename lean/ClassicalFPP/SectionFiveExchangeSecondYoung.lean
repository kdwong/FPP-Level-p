import ClassicalFPP.SectionFiveExchangeCasimir
import ClassicalFPP.SectionFiveExchangeCrossCasimir

/-! An explicit two-row highest tensor in the kernel of partial multiplication. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
open SplitSymplecticEnd (linearPolynomial)
local notation "Pol" => MvPolynomial ExchangeIndex ℂ
local notation "Vec" => (ExchangeIndex → ℂ)
local notation "Mat" => Matrix ExchangeIndex ExchangeIndex ℂ

/-- Multiply the polynomial by the first auxiliary vector, retaining the
second auxiliary vector. Equivariance is the existing tensor functoriality. -/
def exchangePartialMultiplication :
    (Pol ⊗[ℂ] Vec) ⊗[ℂ] Vec →ₗ⁅ℂ,exchangeLie⁆ Pol ⊗[ℂ] Vec :=
  (TensorProduct.LieModule.map exchangeSymmetrizationLieHom
    (LieModuleHom.id : Vec →ₗ⁅ℂ,Mat⁆ Vec)).restrictLie (exchangeSymplecticLie (Fin 2))

theorem exchangePartialMultiplication_tmul (p : Pol) (u v : Vec) :
    exchangePartialMultiplication ((p ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v) =
      (p * linearPolynomial u) ⊗ₜ[ℂ] v := rfl

/-- The prescribed auxiliary coordinate, without choosing another tensor basis. -/
def exchangeDoubleCoordinate (i j : ExchangeIndex) :
    (Pol ⊗[ℂ] Vec) ⊗[ℂ] Vec →ₗ[ℂ] Pol :=
  (exchangeCoordinate i).comp
    ((LinearMap.proj j : (ExchangeIndex → Pol ⊗[ℂ] Vec) →ₗ[ℂ] Pol ⊗[ℂ] Vec).comp
      (TensorProduct.piScalarRight ℂ ℂ (Pol ⊗[ℂ] Vec) ExchangeIndex).toLinearMap)

theorem exchangeDoubleCoordinate_tmul (i j : ExchangeIndex) (p : Pol) (u v : Vec) :
    exchangeDoubleCoordinate i j ((p ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v) = v j • (u i • p) := by
  simp only [exchangeDoubleCoordinate, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, LinearMap.proj_apply, map_smul, exchangeCoordinate_tmul]

/-- The Cartan tensor with exchange weight (n+2,2), in the established
order with the second symplectic plane first. -/
def exchangeSecondYoungVector (n : ℕ) : (Pol ⊗[ℂ] Vec) ⊗[ℂ] Vec :=
  (((X (.inl 1) : Pol) ^ (n + 2)) ⊗ₜ[ℂ] exchangeA) ⊗ₜ[ℂ] exchangeA -
  (((X (.inl 1) : Pol) ^ (n + 1) * X (.inl 0)) ⊗ₜ[ℂ] exchangeB) ⊗ₜ[ℂ] exchangeA -
  (((X (.inl 1) : Pol) ^ (n + 1) * X (.inl 0)) ⊗ₜ[ℂ] exchangeA) ⊗ₜ[ℂ] exchangeB +
  (((X (.inl 1) : Pol) ^ n * X (.inl 0) ^ 2) ⊗ₜ[ℂ] exchangeB) ⊗ₜ[ℂ] exchangeB

theorem exchangeSecondYoungVector_ne_zero (n : ℕ) : exchangeSecondYoungVector n ≠ 0 := by
  intro hz
  have hc : exchangeDoubleCoordinate (.inl 0) (.inl 0) (exchangeSecondYoungVector n) =
      (X (.inl 1) : Pol) ^ (n + 2) := by
    simp [exchangeSecondYoungVector, exchangeDoubleCoordinate_tmul, exchangeA, exchangeB]
  have hzero : (X (.inl 1) : Pol) ^ (n + 2) = 0 := hc.symm.trans
    ((congrArg (exchangeDoubleCoordinate (.inl 0) (.inl 0)) hz).trans
      (exchangeDoubleCoordinate (.inl 0) (.inl 0)).map_zero)
  have hX : (X (.inl 1) : Pol) ≠ 0 := X_ne_zero _
  have hp : (X (.inl 1) : Pol) ^ (n + 2) ≠ 0 := pow_ne_zero (n + 2) hX
  exact hp hzero

theorem exchangeSecondYoungVector_partialMultiplication (n : ℕ) :
    exchangePartialMultiplication (exchangeSecondYoungVector n) = 0 := by
  simp only [exchangeSecondYoungVector, map_sub, map_add, exchangePartialMultiplication_tmul,
    exchangeA, exchangeB, SplitSymplecticEnd.linearPolynomial_basis]
  rw [show ((X (.inl 1) : Pol) ^ (n + 1) * X (.inl 0)) * X (.inl 1) =
      X (.inl 1) ^ (n + 2) * X (.inl 0) by ring,
    show ((X (.inl 1) : Pol) ^ n * X (.inl 0) ^ 2) * X (.inl 1) =
      (X (.inl 1) ^ (n + 1) * X (.inl 0)) * X (.inl 0) by ring]
  abel

end ClassicalFPP.SectionFive
