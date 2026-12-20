import ClassicalFPP.SectionFiveExchangeCasimir
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The trivial-by-symmetric fibre in an actual symplectic symmetric power. -/

noncomputable section
open MvPolynomial Matrix
open scoped BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace ClassicalFPP.SectionFive

open SplitSymplecticEnd (definingDerivation definingPolynomialAction)
local notation "Pol" => MvPolynomial ExchangeIndex ℂ

/-- A nonzero homogeneous polynomial fixed by the first symplectic plane
and highest of weight l on the second plane has total degree l. Thus the
trivial-by-Sym^l fibre cannot occur in Sym^(l+2) of the four-dimensional
symplectic space. All actions are the prescribed exchange root operators. -/
theorem exchangeSymmetric_fibre_highest_degree
    {d l : ℕ} (p : Pol) (hp : p.IsHomogeneous d) (hne : p ≠ 0)
    (hE₀ : ⁅exchangeE 1, p⁆ = 0) (hF₀ : ⁅exchangeF 1, p⁆ = 0)
    (hE₁ : ⁅exchangeE 3, p⁆ = 0) (hweight : ⁅exchangeH 1 0, p⁆ = (l : ℂ) • p) :
    d = l := by
  have hmul₀ : (X (.inl 0) : Pol) * pderiv (.inr 0) p = 0 := by
    change definingDerivation (exchangePositiveRoot 1) p = 0 at hE₀
    simpa only [exchangePositiveRoot, SplitSymplecticEnd.definingDerivation_matrixUnit,
      Derivation.smul_apply, smul_eq_mul] using hE₀
  have hmul₀' : (X (.inr 0) : Pol) * pderiv (.inl 0) p = 0 := by
    change definingDerivation (exchangePositiveRoot 1).transpose p = 0 at hF₀
    simpa only [exchangePositiveRoot, Matrix.transpose_single,
      SplitSymplecticEnd.definingDerivation_matrixUnit,
      Derivation.smul_apply, smul_eq_mul] using hF₀
  have hmul₁ : (X (.inl 1) : Pol) * pderiv (.inr 1) p = 0 := by
    change definingDerivation (exchangePositiveRoot 3) p = 0 at hE₁
    simpa only [exchangePositiveRoot, SplitSymplecticEnd.definingDerivation_matrixUnit,
      Derivation.smul_apply, smul_eq_mul] using hE₁
  have hminus₀ : pderiv (.inr 0) p = 0 :=
    (mul_eq_zero.mp hmul₀).resolve_left (X_ne_zero _)
  have hplus₀ : pderiv (.inl 0) p = 0 :=
    (mul_eq_zero.mp hmul₀').resolve_left (X_ne_zero _)
  have hminus₁ : pderiv (.inr 1) p = 0 :=
    (mul_eq_zero.mp hmul₁).resolve_left (X_ne_zero _)
  have hEuler : (X (.inl 1) : Pol) * pderiv (.inl 1) p = (d : ℂ) • p := by
    simpa only [Fintype.sum_sum_type, Fin.sum_univ_two, hminus₀, hplus₀, hminus₁,
      mul_zero, zero_add, add_zero, Nat.cast_smul_eq_nsmul] using hp.sum_X_mul_pderiv
  have hDsub (M N : Matrix ExchangeIndex ExchangeIndex ℂ) :
      definingDerivation (M - N) = definingDerivation M - definingDerivation N :=
    definingPolynomialAction.map_sub M N
  have hCartan : ⁅exchangeH 1 0, p⁆ =
      (X (.inl 1) : Pol) * pderiv (.inl 1) p - X (.inr 1) * pderiv (.inr 1) p := by
    change definingDerivation (exchangeH 1 0).val p = _
    rw [exchangeH_matrix]
    simp only [one_smul, zero_smul, add_zero, hDsub, Derivation.sub_apply,
      SplitSymplecticEnd.definingDerivation_matrixUnit, Derivation.smul_apply, smul_eq_mul]
  rw [hCartan, hminus₁, mul_zero, sub_zero, hEuler] at hweight
  have hzero : ((d : ℂ) - (l : ℂ)) • p = 0 := by
    rw [sub_smul, hweight, sub_self]
  have hscalar : (d : ℂ) - (l : ℂ) = 0 := (smul_eq_zero.mp hzero).resolve_right hne
  exact_mod_cast sub_eq_zero.mp hscalar

end ClassicalFPP.SectionFive
