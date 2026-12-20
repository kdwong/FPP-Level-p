import ClassicalFPP.SectionFiveExchangeSecondYoung

/-! Coefficients of the actual action on two auxiliary defining factors. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
open SplitSymplecticEnd (definingDerivation)
local notation "Pol" => MvPolynomial ExchangeIndex ℂ
local notation "Vec" => (ExchangeIndex → ℂ)
local notation "Double" => (Pol ⊗[ℂ] Vec) ⊗[ℂ] Vec
local notation "Mat" => Matrix ExchangeIndex ExchangeIndex ℂ
private local instance doubleAddGroup : AddCommGroup Double := TensorProduct.addCommGroup
private local instance doubleModule : Module ℂ Double := TensorProduct.instModule

/-- The original auxiliary coordinates separate all polynomial tensors. -/
theorem exchangeDoubleCoordinate_ext {w z : Double}
    (h : ∀ i j, exchangeDoubleCoordinate i j w = exchangeDoubleCoordinate i j z) : w = z := by
  apply (TensorProduct.piScalarRight ℂ ℂ (Pol ⊗[ℂ] Vec) ExchangeIndex).injective
  funext j
  apply (TensorProduct.piScalarRight ℂ ℂ Pol ExchangeIndex).injective
  funext i
  exact h i j

/-- Each matrix-unit action differentiates the polynomial coefficient and
acts on each of the two prescribed auxiliary coordinates. -/
theorem exchangeDoubleCoordinate_matrixUnit
    (a b i j : ExchangeIndex) (w : Double) :
    exchangeDoubleCoordinate i j ⁅(Matrix.single a b 1 : Mat), w⁆ =
      X a * pderiv b (exchangeDoubleCoordinate i j w) +
        (if i = a then exchangeDoubleCoordinate b j w else 0) +
        (if j = a then exchangeDoubleCoordinate i b w else 0) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw =>
    simp only [lie_add, map_add, hz, hw, mul_add]
    split_ifs <;> abel
  | tmul t v =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw =>
      simp only [TensorProduct.add_tmul, lie_add, map_add, hz, hw, mul_add]
      split_ifs <;> abel
    | tmul p u =>
      simp only [TensorProduct.LieModule.lie_tmul_right, TensorProduct.add_tmul, map_add,
        exchangeDoubleCoordinate_tmul]
      change v j • (u i • definingDerivation (Matrix.single a b 1) p) +
          v j • ((Matrix.single a b 1 *ᵥ u) i • p) +
          (Matrix.single a b 1 *ᵥ v) j • (u i • p) = _
      rw [SplitSymplecticEnd.definingDerivation_matrixUnit]
      simp only [Derivation.smul_apply, Derivation.map_smul, smul_mul_assoc,
        Matrix.single_mulVec_eq, one_mul, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> simp_all [smul_eq_C_mul, mul_smul_comm] <;> ring

/-- On every monomial coefficient, the Euler operator in a single variable
acts by its exponent. -/
theorem exchangePolynomial_coeff_euler (i : ExchangeIndex)
    (d : ExchangeIndex →₀ ℕ) (p : Pol) :
    coeff d (X i * pderiv i p) = (d i : ℂ) * coeff d p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, coeff_add, hp, hq]
  | monomial m c =>
    rw [X_mul_pderiv_monomial]
    rw [coeff_smul]
    by_cases h : m = d
    · subst m
      simp [coeff_monomial, nsmul_eq_mul, mul_comm]
    · simp [coeff_monomial, h, nsmul_eq_mul]

/-- The weight of a monomial tensor under the diagonal matrix with entries
one and minus one on the two specified axes. -/
def exchangeDoubleMonomialWeight (a b : ExchangeIndex)
    (d : ExchangeIndex →₀ ℕ) (i j : ExchangeIndex) : ℤ :=
  (d a : ℤ) - d b + (if i = a then 1 else 0) - (if i = b then 1 else 0) +
    (if j = a then 1 else 0) - (if j = b then 1 else 0)

/-- The diagonal coefficient identity includes both auxiliary weights. -/
theorem exchangeDoubleCoordinate_diagonal_coeff
    (a b i j : ExchangeIndex) (d : ExchangeIndex →₀ ℕ) (w : Double) :
    coeff d (exchangeDoubleCoordinate i j
      ⁅(Matrix.single a a 1 - Matrix.single b b 1 : Mat), w⁆) =
      (exchangeDoubleMonomialWeight a b d i j : ℂ) *
        coeff d (exchangeDoubleCoordinate i j w) := by
  classical
  simp only [sub_lie, map_sub, exchangeDoubleCoordinate_matrixUnit, coeff_sub, coeff_add,
    exchangePolynomial_coeff_euler, exchangeDoubleMonomialWeight,
    Int.cast_add, Int.cast_sub, Int.cast_natCast]
  split_ifs <;> simp_all only [coeff_zero, Int.cast_zero, Int.cast_one] <;> ring

/-- A nonzero monomial coefficient has the prescribed diagonal weight. -/
theorem exchangeDoubleCoordinate_diagonal_weight
    (a b i j : ExchangeIndex) (d : ExchangeIndex →₀ ℕ) (w : Double)
    (r : ℤ) (hw : ⁅(Matrix.single a a 1 - Matrix.single b b 1 : Mat), w⁆ = (r : ℂ) • w)
    (hne : coeff d (exchangeDoubleCoordinate i j w) ≠ 0) :
    exchangeDoubleMonomialWeight a b d i j = r := by
  have he := congrArg (fun z : Double ↦ coeff d (exchangeDoubleCoordinate i j z)) hw
  rw [exchangeDoubleCoordinate_diagonal_coeff] at he
  simp only [map_smul, coeff_smul, smul_eq_mul] at he
  have hz : ((exchangeDoubleMonomialWeight a b d i j : ℂ) - r) *
      coeff d (exchangeDoubleCoordinate i j w) = 0 := by
    rw [sub_mul, he, sub_self]
  have hscalar := (mul_eq_zero.mp hz).resolve_right hne
  exact_mod_cast sub_eq_zero.mp hscalar

/-- The joint weight (0,n+2) in homogeneous degree n+2 has precisely two
possible total monomial contents after including the auxiliary factors:
one second-plane negative axis, or one axis of each first-plane sign. -/
theorem exchangeDoubleCoordinate_joint_weight_support
    (n : ℕ) (w : Double)
    (hhom : ∀ i j, (exchangeDoubleCoordinate i j w).IsHomogeneous (n + 2))
    (hE : ⁅exchangeH 0 1, w⁆ = 0)
    (hF : ⁅exchangeH 1 0, w⁆ = ((n : ℂ) + 2) • w)
    (d : ExchangeIndex →₀ ℕ) (i j : ExchangeIndex)
    (hne : coeff d (exchangeDoubleCoordinate i j w) ≠ 0) :
    let c : ExchangeIndex → ℕ := fun k ↦ d k + (if i = k then 1 else 0) +
      (if j = k then 1 else 0)
    (c (.inl 0) = 0 ∧ c (.inr 0) = 0 ∧ c (.inr 1) = 1 ∧ c (.inl 1) = n + 3) ∨
      (c (.inl 0) = 1 ∧ c (.inr 0) = 1 ∧ c (.inr 1) = 0 ∧ c (.inl 1) = n + 2) := by
  classical
  let c : ExchangeIndex → ℕ := fun k ↦ d k + (if i = k then 1 else 0) +
    (if j = k then 1 else 0)
  change (c (.inl 0) = 0 ∧ c (.inr 0) = 0 ∧ c (.inr 1) = 1 ∧ c (.inl 1) = n + 3) ∨
    (c (.inl 0) = 1 ∧ c (.inr 0) = 1 ∧ c (.inr 1) = 0 ∧ c (.inl 1) = n + 2)
  have hmatE : (exchangeH 0 1).val =
      (Matrix.single (.inl 0) (.inl 0) 1 - Matrix.single (.inr 0) (.inr 0) 1 : Mat) := by
    simpa only [zero_smul, one_smul, zero_add] using exchangeH_matrix 0 1
  have hmatF : (exchangeH 1 0).val =
      (Matrix.single (.inl 1) (.inl 1) 1 - Matrix.single (.inr 1) (.inr 1) 1 : Mat) := by
    simpa only [zero_smul, one_smul, add_zero] using exchangeH_matrix 1 0
  change ⁅(exchangeH 0 1).val, w⁆ = 0 at hE
  change ⁅(exchangeH 1 0).val, w⁆ = ((n : ℂ) + 2) • w at hF
  rw [hmatE] at hE
  rw [hmatF] at hF
  have hwE := exchangeDoubleCoordinate_diagonal_weight (.inl 0) (.inr 0) i j d w 0
    (by simpa only [Int.cast_zero, zero_smul] using hE) hne
  have hwF := exchangeDoubleCoordinate_diagonal_weight (.inl 1) (.inr 1) i j d w
    ((n : ℤ) + 2) (by simpa only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using hF) hne
  have hcast (k : ExchangeIndex) : (c k : ℤ) = (d k : ℤ) +
      (if i = k then 1 else 0) + (if j = k then 1 else 0) := by
    dsimp only [c]
    split_ifs <;> push_cast <;> ring
  have hcE : c (.inl 0) = c (.inr 0) := by
    have ha := hcast (.inl 0)
    have hb := hcast (.inr 0)
    dsimp only [exchangeDoubleMonomialWeight] at hwE
    omega
  have hcF : c (.inl 1) = n + 2 + c (.inr 1) := by
    have hx := hcast (.inl 1)
    have hy := hcast (.inr 1)
    dsimp only [exchangeDoubleMonomialWeight] at hwF
    omega
  have hd : d.degree = n + 2 := by
    by_contra h
    exact hne ((hhom i j).coeff_eq_zero h)
  have hsum : c (.inl 0) + c (.inr 0) + c (.inl 1) + c (.inr 1) = n + 4 := by
    simp only [Finsupp.degree_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_two] at hd
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [c] <;> omega
  omega

end ClassicalFPP.SectionFive
