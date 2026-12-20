import ClassicalFPP.SectionFiveExchangeCasimir
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The symplectic quadratic operator on every homogeneous polynomial. -/

noncomputable section
open MvPolynomial Matrix
open scoped BigOperators Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
open SplitSymplecticEnd (definingDerivation definingPolynomialAction)

local notation "P" => MvPolynomial ExchangeIndex ℂ

def exchangeEuler : Derivation ℂ P P := ∑ i, (X i : P) • pderiv i

theorem exchangeEuler_apply (p : P) : exchangeEuler p = ∑ i, X i * pderiv i p := by
  change Derivation.coeFnAddMonoidHom (∑ i, (X i : P) • pderiv i) p = _
  rw [map_sum]
  simp [Derivation.coeFnAddMonoidHom_apply, smul_eq_mul]

theorem exchange_pderiv_commute (i j : ExchangeIndex) (p : P) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  have hc : ⁅pderiv (R := ℂ) i, pderiv j⁆ = (0 : Derivation ℂ P P) := by
    apply derivation_ext
    intro k
    simp only [Derivation.commutator_apply, pderiv_X, Pi.single_apply, Derivation.zero_apply]
    split_ifs <;> simp
  have he := congrArg (fun D : Derivation ℂ P P ↦ D p) hc
  simpa only [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] using he

/-- The root expression agrees with one half of `E(E+4)`, where `E` is
the Euler derivation. This is an identity on the whole symmetric algebra. -/
theorem exchangeCompactCasimir_euler (p : P) :
    (2 : ℂ) • exchangeCompactCasimir p = exchangeEuler (exchangeEuler p) + (4 : ℂ) • exchangeEuler p := by
  have hact (M : exchangeLie) (q : P) : ⁅M, q⁆ = definingDerivation M.val q := rfl
  have hDadd (M N : exchangeMatrix (Fin 2)) :
      definingDerivation (M + N) = definingDerivation M + definingDerivation N :=
    definingPolynomialAction.map_add M N
  have hDsub (M N : exchangeMatrix (Fin 2)) :
      definingDerivation (M - N) = definingDerivation M - definingDerivation N :=
    definingPolynomialAction.map_sub M N
  simp only [exchangeCompactCasimir, exchangeRootPair, LinearMap.add_apply, LinearMap.smul_apply,
    pow_two, Module.End.mul_apply, LieModule.toEnd_apply_apply, hact, exchangeH_matrix,
    one_smul, zero_smul, add_zero, zero_add,
    exchangeE, exchangeF, exchangePositiveRoot, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_single, hDadd, hDsub, SplitSymplecticEnd.definingDerivation_matrixUnit,
    Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply, smul_add, smul_smul]
  norm_num
  simp only [exchangeEuler_apply, Fintype.sum_sum_type, Fin.sum_univ_two, map_add,
    pderiv_mul, pderiv_X, Pi.single_apply, smul_eq_C_mul, map_ofNat]
  norm_num [Sum.inl_ne_inr, Sum.inr_ne_inl]
  simp only [exchange_pderiv_commute (Sum.inr 1) (Sum.inl 1) p,
    exchange_pderiv_commute (Sum.inr 0) (Sum.inl 0) p,
    exchange_pderiv_commute (Sum.inl 1) (Sum.inl 0) p,
    exchange_pderiv_commute (Sum.inr 0) (Sum.inl 1) p,
    exchange_pderiv_commute (Sum.inr 1) (Sum.inl 0) p,
    exchange_pderiv_commute (Sum.inr 1) (Sum.inr 0) p]
  ring

/-- The Casimir scalar is proved on the entire symmetric power, without
assuming its irreducibility. -/
theorem exchangeCompactCasimir_homogeneous {d : ℕ} (p : P) (hp : p.IsHomogeneous d) :
    exchangeCompactCasimir p = ((d : ℂ) * (d + 4) / 2) • p := by
  have he : exchangeEuler p = (d : ℂ) • p := by
    rw [exchangeEuler_apply]
    simpa only [Nat.cast_smul_eq_nsmul] using hp.sum_X_mul_pderiv
  apply smul_right_injective P (show (2 : ℂ) ≠ 0 by norm_num)
  dsimp only
  rw [exchangeCompactCasimir_euler, he, Derivation.map_smul, he]
  module

theorem exchangeSymmetricPower_Casimir (d : ℕ) :
    exchangeCompactCasimir ((X (Sum.inl 1) : P) ^ d) =
      ((d : ℂ) * (d + 4) / 2) • (X (Sum.inl 1) : P) ^ d :=
  exchangeCompactCasimir_homogeneous _ (isHomogeneous_X_pow _ _)

end ClassicalFPP.SectionFive
