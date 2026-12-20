import ClassicalFPP.SectionFiveExchangeWitness

/-! Highest-weight equations for the nonzero symplectic exchange vector. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

open SplitSymplecticEnd (linearPolynomial definingDerivation)

local notation "P" => MvPolynomial ExchangeIndex ℂ
local notation "𝔤" => exchangeMatrix (Fin 2)

theorem exchange_power_eigen (M : 𝔤) (i : ExchangeIndex) (c : ℂ)
    (hi : M *ᵥ Pi.single i 1 = c • Pi.single i 1) (n : ℕ) :
    definingDerivation M ((X i : P) ^ n) = (n * c) • (X i : P) ^ n := by
  have hx : definingDerivation M (X i) = c • (X i : P) := by
    rw [SplitSymplecticEnd.definingDerivation_X, hi, map_smul,
      SplitSymplecticEnd.linearPolynomial_basis]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, Derivation.leibniz, ih, hx, smul_eq_C_mul, smul_eq_mul,
      Nat.cast_add, Nat.cast_one, map_add, map_mul, map_one]
    ring

/-- Every matrix preserving the flag `ℂb ⊂ ℂa + ℂb` acts on the exchange
line by the character `u + (n+1)v`. -/
theorem exchangeVector_triangular (M : 𝔤) (u v c : ℂ)
    (ha : M *ᵥ exchangeA = u • exchangeA + c • exchangeB)
    (hb : M *ᵥ exchangeB = v • exchangeB) (n : ℕ) :
    ⁅M, exchangeVector n⁆ = (u + (n + 1) * v) • exchangeVector n := by
  have hpa : definingDerivation M (X (.inl 0)) = u • (X (.inl 0) : P) + c • X (.inl 1) := by
    rw [SplitSymplecticEnd.definingDerivation_X]
    change linearPolynomial (M *ᵥ exchangeA) = _
    rw [ha, map_add, map_smul, map_smul]
    simp only [exchangeA, exchangeB, SplitSymplecticEnd.linearPolynomial_basis]
  have hpow := exchange_power_eigen M (.inl 1) v hb
  simp only [exchangeVector, lie_sub, TensorProduct.LieModule.lie_tmul_right]
  change (definingDerivation M ((X (Sum.inl 1) : P) ^ (n + 1)) ⊗ₜ[ℂ] exchangeA) +
      (((X (Sum.inl 1) : P) ^ (n + 1)) ⊗ₜ[ℂ] (M *ᵥ exchangeA)) -
      ((definingDerivation M ((X (Sum.inl 0) : P) * X (Sum.inl 1) ^ n) ⊗ₜ[ℂ] exchangeB) +
        (((X (Sum.inl 0) : P) * X (Sum.inl 1) ^ n) ⊗ₜ[ℂ] (M *ᵥ exchangeB))) = _
  have hp : definingDerivation M (X (.inl 0) * X (.inl 1) ^ n) =
      (u + n * v) • ((X (.inl 0) : P) * X (.inl 1) ^ n) +
        c • (X (.inl 1) : P) ^ (n + 1) := by
    rw [Derivation.leibniz, hpa, hpow n, pow_succ]
    simp only [smul_eq_C_mul, smul_eq_mul, map_add, map_mul]
    ring
  rw [hpow (n + 1), hp, ha, hb]
  simp only [TensorProduct.tmul_add, TensorProduct.add_tmul,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', Nat.cast_add, Nat.cast_one]
  module

/-- The diagonal symplectic Cartan, with the `b` coordinate first. -/
def exchangeCartan (u v : ℂ) : 𝔤 :=
  diagonal (Sum.elim (fun i : Fin 2 ↦ if i = 0 then v else u)
    (fun i : Fin 2 ↦ if i = 0 then -v else -u))

/-- The four standard positive roots, ordered by `b > a > -a > -b`. -/
def exchangePositiveRoot : Fin 4 → 𝔤
  | 0 => single (.inl 1) (.inl 0) 1 - single (.inr 0) (.inr 1) 1
  | 1 => single (.inl 0) (.inr 0) 1
  | 2 => single (.inl 1) (.inr 0) 1 + single (.inl 0) (.inr 1) 1
  | 3 => single (.inl 1) (.inr 1) 1

theorem exchangeCartan_mem (u v : ℂ) : exchangeCartan u v ∈ exchangeSymplecticLie (Fin 2) := by
  apply (mem_skewAdjointMatricesSubmodule (Matrix.J (Fin 2) ℂ) _).mpr
  change (exchangeCartan u v).transpose * Matrix.J (Fin 2) ℂ =
    Matrix.J (Fin 2) ℂ * (-exchangeCartan u v)
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [exchangeCartan, Matrix.J, Matrix.mul_apply, diagonal, fromBlocks]

theorem exchangePositiveRoot_mem (i : Fin 4) :
    exchangePositiveRoot i ∈ exchangeSymplecticLie (Fin 2) := by
  apply (mem_skewAdjointMatricesSubmodule (Matrix.J (Fin 2) ℂ) _).mpr
  change (exchangePositiveRoot i).transpose * Matrix.J (Fin 2) ℂ =
    Matrix.J (Fin 2) ℂ * (-exchangePositiveRoot i)
  fin_cases i <;> ext (j | j) (k | k) <;> fin_cases j <;> fin_cases k <;>
    norm_num [exchangePositiveRoot, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, single, fromBlocks, Matrix.one_apply, Sum.inl_ne_inr, Sum.inr_ne_inl]

theorem exchangeCartan_vectors (u v : ℂ) :
    exchangeCartan u v *ᵥ exchangeA = v • exchangeA ∧
      exchangeCartan u v *ᵥ exchangeB = u • exchangeB := by
  constructor
  · ext (i | i) <;> fin_cases i <;> simp [exchangeCartan, exchangeA, mulVec_diagonal]
  · ext (i | i) <;> fin_cases i <;> simp [exchangeCartan, exchangeB, mulVec_diagonal]

theorem exchangeVector_cartan (n : ℕ) (u v : ℂ) :
    ⁅exchangeCartan u v, exchangeVector n⁆ = (n * u + v + u) • exchangeVector n := by
  have ha : exchangeCartan u v *ᵥ exchangeA = v • exchangeA + (0 : ℂ) • exchangeB := by
    simpa using (exchangeCartan_vectors u v).1
  have hb := (exchangeCartan_vectors u v).2
  convert exchangeVector_triangular (exchangeCartan u v) v u 0 ha hb n using 1; ring

theorem exchangePositiveRoot_vectors (i : Fin 4) :
    exchangePositiveRoot i *ᵥ exchangeA = (if i = 0 then 1 else 0 : ℂ) • exchangeB ∧
      exchangePositiveRoot i *ᵥ exchangeB = 0 := by
  constructor
  · fin_cases i <;> ext (j | j) <;> fin_cases j <;>
      simp [exchangePositiveRoot, exchangeA, exchangeB]
  · fin_cases i <;> ext (j | j) <;> fin_cases j <;> simp [exchangePositiveRoot, exchangeB]

theorem exchangeVector_positive (n : ℕ) (i : Fin 4) :
    ⁅exchangePositiveRoot i, exchangeVector n⁆ = 0 := by
  have ha : exchangePositiveRoot i *ᵥ exchangeA =
      (0 : ℂ) • exchangeA + (if i = 0 then 1 else 0 : ℂ) • exchangeB := by
    simpa using (exchangePositiveRoot_vectors i).1
  have hb : exchangePositiveRoot i *ᵥ exchangeB = (0 : ℂ) • exchangeB := by
    simpa using (exchangePositiveRoot_vectors i).2
  simpa using exchangeVector_triangular (exchangePositiveRoot i) 0 0
    (if i = 0 then 1 else 0) ha hb n

end ClassicalFPP.SectionFive
