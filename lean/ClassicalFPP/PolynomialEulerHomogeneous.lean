import SharedGK.Modules.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Data.Complex.Basic

/-! The homogeneous eigenspaces of the polynomial Euler derivation. -/

noncomputable section
open MvPolynomial

namespace ClassicalFPP.PolynomialEuler

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "P" => MvPolynomial I ℂ

/-- The Euler derivation $∑_i X_i ∂/∂ X_i$. -/
def euler : Derivation ℂ P P := ∑ i : I, (X i : P) • pderiv i

theorem euler_apply (p : P) : euler p = ∑ i : I, X i * pderiv i p := by
  change (Derivation.coeFnAddMonoidHom
    (∑ i : I, (X i : P) • pderiv i)) p = _
  rw [map_sum]
  simp only [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply,
    Derivation.smul_apply, smul_eq_mul]

@[simp] theorem euler_X (i : I) : euler (X i : P) = X i := by
  simp [euler_apply, pderiv_X, Pi.single_apply, mul_ite, eq_comm]

theorem coeff_euler (p : P) (d : I →₀ ℕ) :
    coeff d (euler p) = (d.degree : ℂ) * coeff d p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq, mul_add]
  | monomial c a =>
    rw [euler_apply, (isHomogeneous_monomial a (n := c.degree) rfl).sum_X_mul_pderiv,
      ← Nat.cast_smul_eq_nsmul ℂ, coeff_smul, smul_eq_mul]
    by_cases h : d = c
    · subst d; rfl
    · simp [coeff_monomial, h, Ne.symm h]

/-- Over the complex field, the eigenspace of the Euler derivation with eigenvalue
$n$ is exactly the space of homogeneous polynomials of degree $n$. -/
theorem euler_eq_smul_iff (n : ℕ) (p : P) :
    euler p = (n : ℂ) • p ↔ p.IsHomogeneous n := by
  constructor
  · intro h
    change ∀ ⦃d⦄, coeff d p ≠ 0 → Finsupp.weight (1 : I → ℕ) d = n
    intro d hc
    have he := congrArg (coeff d) h
    rw [coeff_euler, coeff_smul, smul_eq_mul] at he
    have hn : d.degree = n := by
      exact_mod_cast (mul_right_cancel₀ hc he)
    exact (DFunLike.congr_fun (Finsupp.degree_eq_weight_one (R := ℕ)) d).symm.trans hn
  · intro h
    rw [euler_apply, h.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul ℂ]

end ClassicalFPP.PolynomialEuler
