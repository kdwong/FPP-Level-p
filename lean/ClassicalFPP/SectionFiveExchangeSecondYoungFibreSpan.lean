import ClassicalFPP.SectionFiveExchangeDoubleCoordinates
import ClassicalFPP.SectionFiveExchangeSecondYoungHighest

/-! Partial multiplication on the prescribed six monomial tensors. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
local notation "Pol" => MvPolynomial ExchangeIndex ℂ
local notation "Vec" => (ExchangeIndex → ℂ)
local notation "Double" => (Pol ⊗[ℂ] Vec) ⊗[ℂ] Vec
local notation "Mat" => Matrix ExchangeIndex ExchangeIndex ℂ
private local instance doubleAddGroup : AddCommGroup Double := TensorProduct.addCommGroup
private local instance doubleModule : Module ℂ Double := TensorProduct.instModule
local notation "ia" => (Sum.inl (0 : Fin 2) : ExchangeIndex)
local notation "ib" => (Sum.inr (0 : Fin 2) : ExchangeIndex)
local notation "ix" => (Sum.inl (1 : Fin 2) : ExchangeIndex)
local notation "iy" => (Sum.inr (1 : Fin 2) : ExchangeIndex)
local notation "aₚ" => (X ia : Pol)
local notation "bₚ" => (X ib : Pol)
local notation "xₚ" => (X ix : Pol)
local notation "yₚ" => (X iy : Pol)

/-- The Casimir eigenvalue follows from the established highest-weight
formula, with the original exchange normalization. -/
theorem exchangeSecondYoungVector_Casimir (n : ℕ) :
    exchangeCompactCasimir (exchangeSecondYoungVector n) =
      ((((n : ℂ) + 2) * (n + 6) + 8) / 2) • exchangeSecondYoungVector n := by
  have hA : ⁅exchangeH 1 0, exchangeSecondYoungVector n⁆ =
      ((n : ℂ) + 2) • exchangeSecondYoungVector n := by
    simpa only [mul_one, mul_zero, add_zero] using exchangeSecondYoungVector_cartan n 1 0
  have hB : ⁅exchangeH 0 1, exchangeSecondYoungVector n⁆ =
      (2 : ℂ) • exchangeSecondYoungVector n := by
    simpa only [mul_zero, zero_add, mul_one] using exchangeSecondYoungVector_cartan n 0 1
  convert exchangeCompactCasimir_highest _ _ (exchangeSecondYoungVector n) hA hB
    (exchangeSecondYoungVector_positive n) using 1 <;> congr 1 <;> ring

/-- A polynomial tensor on two prescribed auxiliary axes. -/
def exchangeDoubleAxis (p : Pol) (i j : ExchangeIndex) : Double :=
  (p ⊗ₜ[ℂ] Pi.single i 1) ⊗ₜ[ℂ] Pi.single j 1

/-- The six symmetric auxiliary tensors with total monomial content
x^(n+3)y or abx^(n+2). -/
def exchangeSecondYoungFibreCombination (n : ℕ) (c : Fin 6 → ℂ) : Double :=
  c 0 • exchangeDoubleAxis (xₚ ^ (n + 1) * yₚ) ix ix +
  c 1 • exchangeDoubleAxis (aₚ * bₚ * xₚ ^ n) ix ix +
  c 2 • (exchangeDoubleAxis (xₚ ^ (n + 2)) ix iy +
    exchangeDoubleAxis (xₚ ^ (n + 2)) iy ix) +
  c 3 • (exchangeDoubleAxis (aₚ * xₚ ^ (n + 1)) ib ix +
    exchangeDoubleAxis (aₚ * xₚ ^ (n + 1)) ix ib) +
  c 4 • (exchangeDoubleAxis (bₚ * xₚ ^ (n + 1)) ia ix +
    exchangeDoubleAxis (bₚ * xₚ ^ (n + 1)) ix ia) +
  c 5 • (exchangeDoubleAxis (xₚ ^ (n + 2)) ia ib +
    exchangeDoubleAxis (xₚ ^ (n + 2)) ib ia)

private theorem polynomial_eq_two_monomials (p : Pol)
    (d₀ d₁ : ExchangeIndex →₀ ℕ) (hne : d₀ ≠ d₁)
    (hs : ∀ d, coeff d p ≠ 0 → d = d₀ ∨ d = d₁) :
    p = monomial d₀ (coeff d₀ p) + monomial d₁ (coeff d₁ p) := by
  classical
  ext d
  rcases eq_or_ne d d₀ with rfl | h₀
  · simp [coeff_add, coeff_monomial, hne, Ne.symm hne]
  rcases eq_or_ne d d₁ with rfl | h₁
  · simp [coeff_add, coeff_monomial, hne, Ne.symm hne]
  have hz : coeff d p = 0 := by
    by_contra hn
    exact (hs d hn).elim h₀ h₁
  simp [coeff_add, coeff_monomial, hz, Ne.symm h₀, Ne.symm h₁]

/-- The prescribed six tensors span the actual symmetric joint weight space,
including all nonnegative values of n. -/
theorem exchangeSecondYoungFibre_span (n : ℕ) (w : Double)
    (hhom : ∀ i j, (exchangeDoubleCoordinate i j w).IsHomogeneous (n + 2))
    (hE : ⁅exchangeH 0 1, w⁆ = 0)
    (hF : ⁅exchangeH 1 0, w⁆ = ((n : ℂ) + 2) • w)
    (hsym : ∀ i j, exchangeDoubleCoordinate i j w = exchangeDoubleCoordinate j i w) :
    ∃ c : Fin 6 → ℂ, w = exchangeSecondYoungFibreCombination n c := by
  classical
  let e₀ : ExchangeIndex →₀ ℕ := Finsupp.single ix (n + 1) + Finsupp.single iy 1
  let e₁ : ExchangeIndex →₀ ℕ := Finsupp.single ia 1 + Finsupp.single ib 1 + Finsupp.single ix n
  let e₂ : ExchangeIndex →₀ ℕ := Finsupp.single ix (n + 2)
  let e₃ : ExchangeIndex →₀ ℕ := Finsupp.single ia 1 + Finsupp.single ix (n + 1)
  let e₄ : ExchangeIndex →₀ ℕ := Finsupp.single ib 1 + Finsupp.single ix (n + 1)
  have hs (i j : ExchangeIndex) (d : ExchangeIndex →₀ ℕ)
      (hn : coeff d (exchangeDoubleCoordinate i j w) ≠ 0) :=
    exchangeDoubleCoordinate_joint_weight_support n w hhom hE hF d i j hn
  have hxxSupport : ∀ d, coeff d (exchangeDoubleCoordinate ix ix w) ≠ 0 →
      d = e₀ ∨ d = e₁ := by
    intro d hn
    rcases hs ix ix d hn with h | h
    · left
      ext (k | k) <;> fin_cases k <;>
        norm_num [e₀, Finsupp.single_apply, Sum.inl_ne_inr, Sum.inr_ne_inl] at h ⊢ <;> omega
    · right
      ext (k | k) <;> fin_cases k <;>
        norm_num [e₁, Finsupp.single_apply, Sum.inl_ne_inr, Sum.inr_ne_inl] at h ⊢ <;> omega
  have he : e₀ ≠ e₁ := by
    intro h
    have he := congrArg (fun d : ExchangeIndex →₀ ℕ ↦ d iy) h
    norm_num [e₀, e₁, Finsupp.single_apply, Sum.inl_ne_inr, Sum.inr_ne_inl] at he
  have hxx := polynomial_eq_two_monomials (exchangeDoubleCoordinate ix ix w) e₀ e₁ he hxxSupport
  have hxy : exchangeDoubleCoordinate ix iy w =
      monomial e₂ (coeff e₂ (exchangeDoubleCoordinate ix iy w)) := by
    apply eq_monomial_of_support_subset_singleton
    intro d hd
    rcases hs ix iy d (mem_support_iff.mp hd) with h | h
    · ext (k | k) <;> fin_cases k <;>
        norm_num [e₂, Finsupp.single_apply, Sum.inl_ne_inr, Sum.inr_ne_inl] at h ⊢ <;> omega
    · norm_num at h <;> omega
  have hax : exchangeDoubleCoordinate ia ix w =
      monomial e₄ (coeff e₄ (exchangeDoubleCoordinate ia ix w)) := by
    apply eq_monomial_of_support_subset_singleton
    intro d hd
    rcases hs ia ix d (mem_support_iff.mp hd) with h | h
    · norm_num at h <;> omega
    · ext (k | k) <;> fin_cases k <;>
        norm_num [e₄, Finsupp.single_apply, Sum.inl_ne_inr, Sum.inr_ne_inl] at h ⊢ <;> omega
  have hbx : exchangeDoubleCoordinate ib ix w =
      monomial e₃ (coeff e₃ (exchangeDoubleCoordinate ib ix w)) := by
    apply eq_monomial_of_support_subset_singleton
    intro d hd
    rcases hs ib ix d (mem_support_iff.mp hd) with h | h
    · norm_num at h <;> omega
    · ext (k | k) <;> fin_cases k <;>
        norm_num [e₃, Finsupp.single_apply, Sum.inl_ne_inr, Sum.inr_ne_inl] at h ⊢ <;> omega
  have hab : exchangeDoubleCoordinate ia ib w =
      monomial e₂ (coeff e₂ (exchangeDoubleCoordinate ia ib w)) := by
    apply eq_monomial_of_support_subset_singleton
    intro d hd
    rcases hs ia ib d (mem_support_iff.mp hd) with h | h
    · norm_num at h <;> omega
    · ext (k | k) <;> fin_cases k <;>
        norm_num [e₂, Finsupp.single_apply, Sum.inl_ne_inr, Sum.inr_ne_inl] at h ⊢ <;> omega
  have haa : exchangeDoubleCoordinate ia ia w = 0 := by
    apply MvPolynomial.ext
    intro d
    simp only [coeff_zero]
    by_contra hn
    rcases hs ia ia d hn with h | h <;> norm_num at h <;> omega
  have hay : exchangeDoubleCoordinate ia iy w = 0 := by
    apply MvPolynomial.ext
    intro d
    simp only [coeff_zero]
    by_contra hn
    rcases hs ia iy d hn with h | h <;> norm_num at h <;> omega
  have hbb : exchangeDoubleCoordinate ib ib w = 0 := by
    apply MvPolynomial.ext
    intro d
    simp only [coeff_zero]
    by_contra hn
    rcases hs ib ib d hn with h | h <;> norm_num at h <;> omega
  have hby : exchangeDoubleCoordinate ib iy w = 0 := by
    apply MvPolynomial.ext
    intro d
    simp only [coeff_zero]
    by_contra hn
    rcases hs ib iy d hn with h | h <;> norm_num at h <;> omega
  have hyy : exchangeDoubleCoordinate iy iy w = 0 := by
    apply MvPolynomial.ext
    intro d
    simp only [coeff_zero]
    by_contra hn
    rcases hs iy iy d hn with h | h <;> norm_num at h <;> omega
  have hxa := (hsym ix ia).trans hax
  have hxb := (hsym ix ib).trans hbx
  have hyx := (hsym iy ix).trans hxy
  have hba := (hsym ib ia).trans hab
  have hya := (hsym iy ia).trans hay
  have hyb := (hsym iy ib).trans hby
  let c : Fin 6 → ℂ := ![
    coeff e₀ (exchangeDoubleCoordinate ix ix w),
    coeff e₁ (exchangeDoubleCoordinate ix ix w),
    coeff e₂ (exchangeDoubleCoordinate ix iy w),
    coeff e₃ (exchangeDoubleCoordinate ib ix w),
    coeff e₄ (exchangeDoubleCoordinate ia ix w),
    coeff e₂ (exchangeDoubleCoordinate ia ib w)]
  refine ⟨c, ?_⟩
  apply exchangeDoubleCoordinate_ext
  intro i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j
  · change exchangeDoubleCoordinate ia ia w =
      exchangeDoubleCoordinate ia ia (exchangeSecondYoungFibreCombination n c)
    rw [haa]
    simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
      exchangeDoubleCoordinate_tmul, Pi.single_apply, c, e₀, e₁, e₂, e₃, e₄,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul, smul_monomial,
      Finsupp.smul_single, smul_eq_mul]
  · change exchangeDoubleCoordinate ia ix w =
      exchangeDoubleCoordinate ia ix (exchangeSecondYoungFibreCombination n c)
    rw [hax]
    simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
      exchangeDoubleCoordinate_tmul, Pi.single_apply, c, e₀, e₁, e₂, e₃, e₄,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul, smul_monomial,
      Finsupp.smul_single, smul_eq_mul]
  · change exchangeDoubleCoordinate ix ia w =
      exchangeDoubleCoordinate ix ia (exchangeSecondYoungFibreCombination n c)
    rw [hxa]
    simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
      exchangeDoubleCoordinate_tmul, Pi.single_apply, c, e₀, e₁, e₂, e₃, e₄,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul, smul_monomial,
      Finsupp.smul_single, smul_eq_mul]
  · change exchangeDoubleCoordinate ix ix w =
      exchangeDoubleCoordinate ix ix (exchangeSecondYoungFibreCombination n c)
    rw [hxx]
    simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
      exchangeDoubleCoordinate_tmul, Pi.single_apply, c, e₀, e₁, e₂, e₃, e₄,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul, smul_monomial,
      Finsupp.smul_single, smul_eq_mul]
  · change exchangeDoubleCoordinate ia ib w =
      exchangeDoubleCoordinate ia ib (exchangeSecondYoungFibreCombination n c)
    rw [hab]
    simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
      exchangeDoubleCoordinate_tmul, Pi.single_apply, c, e₀, e₁, e₂, e₃, e₄,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul, smul_monomial,
      Finsupp.smul_single, smul_eq_mul]
  · change exchangeDoubleCoordinate ia iy w =
      exchangeDoubleCoordinate ia iy (exchangeSecondYoungFibreCombination n c)
    rw [hay]
    simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
      exchangeDoubleCoordinate_tmul, Pi.single_apply, c, e₀, e₁, e₂, e₃, e₄,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul, smul_monomial,
      Finsupp.smul_single, smul_eq_mul]
  · change exchangeDoubleCoordinate ix ib w =
      exchangeDoubleCoordinate ix ib (exchangeSecondYoungFibreCombination n c)
    rw [hxb]
    simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
      exchangeDoubleCoordinate_tmul, Pi.single_apply, c, e₀, e₁, e₂, e₃, e₄,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul, smul_monomial,
      Finsupp.smul_single, smul_eq_mul]
  · change exchangeDoubleCoordinate ix iy w =
      exchangeDoubleCoordinate ix iy (exchangeSecondYoungFibreCombination n c)
    rw [hxy]
    simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
      exchangeDoubleCoordinate_tmul, Pi.single_apply, c, e₀, e₁, e₂, e₃, e₄,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul, smul_monomial,
      Finsupp.smul_single, smul_eq_mul]
  · change exchangeDoubleCoordinate ib ia w =
      exchangeDoubleCoordinate ib ia (exchangeSecondYoungFibreCombination n c)
    rw [hba]
    simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
      exchangeDoubleCoordinate_tmul, Pi.single_apply, c, e₀, e₁, e₂, e₃, e₄,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul, smul_monomial,
      Finsupp.smul_single, smul_eq_mul]
  · change exchangeDoubleCoordinate ib ix w =
      exchangeDoubleCoordinate ib ix (exchangeSecondYoungFibreCombination n c)
    rw [hbx]
    simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
      exchangeDoubleCoordinate_tmul, Pi.single_apply, c, e₀, e₁, e₂, e₃, e₄,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul, smul_monomial,
      Finsupp.smul_single, smul_eq_mul]
  · change exchangeDoubleCoordinate iy ia w =
      exchangeDoubleCoordinate iy ia (exchangeSecondYoungFibreCombination n c)
    rw [hya]
    simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
      exchangeDoubleCoordinate_tmul, Pi.single_apply, c, e₀, e₁, e₂, e₃, e₄,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul, smul_monomial,
      Finsupp.smul_single, smul_eq_mul]
  · change exchangeDoubleCoordinate iy ix w =
      exchangeDoubleCoordinate iy ix (exchangeSecondYoungFibreCombination n c)
    rw [hyx]
    simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
      exchangeDoubleCoordinate_tmul, Pi.single_apply, c, e₀, e₁, e₂, e₃, e₄,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul, smul_monomial,
      Finsupp.smul_single, smul_eq_mul]
  · change exchangeDoubleCoordinate ib ib w =
      exchangeDoubleCoordinate ib ib (exchangeSecondYoungFibreCombination n c)
    rw [hbb]
    simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
      exchangeDoubleCoordinate_tmul, Pi.single_apply, c, e₀, e₁, e₂, e₃, e₄,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul, smul_monomial,
      Finsupp.smul_single, smul_eq_mul]
  · change exchangeDoubleCoordinate ib iy w =
      exchangeDoubleCoordinate ib iy (exchangeSecondYoungFibreCombination n c)
    rw [hby]
    simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
      exchangeDoubleCoordinate_tmul, Pi.single_apply, c, e₀, e₁, e₂, e₃, e₄,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul, smul_monomial,
      Finsupp.smul_single, smul_eq_mul]
  · change exchangeDoubleCoordinate iy ib w =
      exchangeDoubleCoordinate iy ib (exchangeSecondYoungFibreCombination n c)
    rw [hyb]
    simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
      exchangeDoubleCoordinate_tmul, Pi.single_apply, c, e₀, e₁, e₂, e₃, e₄,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul, smul_monomial,
      Finsupp.smul_single, smul_eq_mul]
  · change exchangeDoubleCoordinate iy iy w =
      exchangeDoubleCoordinate iy iy (exchangeSecondYoungFibreCombination n c)
    rw [hyy]
    simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
      exchangeDoubleCoordinate_tmul, Pi.single_apply, c, e₀, e₁, e₂, e₃, e₄,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul, smul_monomial,
      Finsupp.smul_single, smul_eq_mul]

private theorem fibre_first_square (n : ℕ) (c : Fin 6 → ℂ) :
    exchangeDoubleCoordinate ix ix ⁅exchangeE 1, exchangeSecondYoungFibreCombination n c⁆ =
      (c 1) • (aₚ ^ 2 * xₚ ^ n) := by
  change exchangeDoubleCoordinate ix ix
    ⁅(Matrix.single ia ib 1 : Mat), exchangeSecondYoungFibreCombination n c⁆ = _
  rw [exchangeDoubleCoordinate_matrixUnit]
  simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
    exchangeDoubleCoordinate_tmul, Pi.single_apply, pderiv_mul, pderiv_pow,
    smul_eq_C_mul, map_ofNat] <;> ring_nf <;> simp [map_ofNat]

private theorem fibre_first_mixed (n : ℕ) (c : Fin 6 → ℂ) :
    exchangeDoubleCoordinate ia ix ⁅exchangeE 1, exchangeSecondYoungFibreCombination n c⁆ =
      (c 3 + c 4) • (aₚ * xₚ ^ (n + 1)) := by
  change exchangeDoubleCoordinate ia ix
    ⁅(Matrix.single ia ib 1 : Mat), exchangeSecondYoungFibreCombination n c⁆ = _
  rw [exchangeDoubleCoordinate_matrixUnit]
  simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
    exchangeDoubleCoordinate_tmul, Pi.single_apply, pderiv_mul, pderiv_pow,
    smul_eq_C_mul, map_ofNat] <;> ring_nf <;> simp [map_ofNat]

private theorem fibre_first_auxiliary (n : ℕ) (c : Fin 6 → ℂ) :
    exchangeDoubleCoordinate ia ia ⁅exchangeE 1, exchangeSecondYoungFibreCombination n c⁆ =
      (2 * c 5) • (xₚ ^ (n + 2)) := by
  change exchangeDoubleCoordinate ia ia
    ⁅(Matrix.single ia ib 1 : Mat), exchangeSecondYoungFibreCombination n c⁆ = _
  rw [exchangeDoubleCoordinate_matrixUnit]
  simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
    exchangeDoubleCoordinate_tmul, Pi.single_apply, pderiv_mul, pderiv_pow,
    smul_eq_C_mul, map_ofNat] <;> ring_nf <;> simp [map_ofNat]

private theorem fibre_second_square (n : ℕ) (c : Fin 6 → ℂ) :
    exchangeDoubleCoordinate ix ix ⁅exchangeE 3, exchangeSecondYoungFibreCombination n c⁆ =
      (c 0 + 2 * c 2) • (xₚ ^ (n + 2)) := by
  change exchangeDoubleCoordinate ix ix
    ⁅(Matrix.single ix iy 1 : Mat), exchangeSecondYoungFibreCombination n c⁆ = _
  rw [exchangeDoubleCoordinate_matrixUnit]
  simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
    exchangeDoubleCoordinate_tmul, Pi.single_apply, pderiv_mul, pderiv_pow,
    smul_eq_C_mul, map_ofNat] <;> ring_nf <;> simp [map_ofNat]

private theorem fibre_multiply_second_negative (n : ℕ) (c : Fin 6 → ℂ) :
    exchangeCoordinate iy (exchangePartialMultiplication (exchangeSecondYoungFibreCombination n c)) =
      (c 2) • (xₚ ^ (n + 3)) := by
  simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
    exchangePartialMultiplication_tmul, exchangeCoordinate_tmul,
    SplitSymplecticEnd.linearPolynomial_basis, Pi.single_apply, smul_eq_C_mul, map_ofNat] <;> ring_nf <;> simp [map_ofNat]

private theorem fibre_multiply_first_negative (n : ℕ) (c : Fin 6 → ℂ) :
    exchangeCoordinate ib (exchangePartialMultiplication (exchangeSecondYoungFibreCombination n c)) =
      (c 3 + c 5) • (aₚ * xₚ ^ (n + 2)) := by
  simp [exchangeSecondYoungFibreCombination, exchangeDoubleAxis,
    exchangePartialMultiplication_tmul, exchangeCoordinate_tmul,
    SplitSymplecticEnd.linearPolynomial_basis, Pi.single_apply, smul_eq_C_mul, map_ofNat] <;> ring_nf <;> simp [map_ofNat]

/-- Partial multiplication is injective on the simultaneous highest vectors
in the six-dimensional joint weight space. -/
theorem exchangeSecondYoungFibreCombination_eq_zero
    (n : ℕ) (c : Fin 6 → ℂ)
    (hE : ⁅exchangeE 1, exchangeSecondYoungFibreCombination n c⁆ = 0)
    (hF : ⁅exchangeE 3, exchangeSecondYoungFibreCombination n c⁆ = 0)
    (hm : exchangePartialMultiplication (exchangeSecondYoungFibreCombination n c) = 0) :
    exchangeSecondYoungFibreCombination n c = 0 := by
  have hXa : aₚ ≠ 0 := X_ne_zero _
  have hXx : xₚ ≠ 0 := X_ne_zero _
  have hp : xₚ ^ (n + 2) ≠ 0 := pow_ne_zero _ hXx
  have h1 : c 1 = 0 := by
    have hz : c 1 • (aₚ ^ 2 * xₚ ^ n) = 0 := by
      rw [← fibre_first_square n c, hE, map_zero]
    exact (smul_eq_zero.mp hz).resolve_right (mul_ne_zero (pow_ne_zero _ hXa) (pow_ne_zero _ hXx))
  have h34 : c 3 + c 4 = 0 := by
    have hz : (c 3 + c 4) • (aₚ * xₚ ^ (n + 1)) = 0 := by
      rw [← fibre_first_mixed n c, hE, map_zero]
    exact (smul_eq_zero.mp hz).resolve_right (mul_ne_zero hXa (pow_ne_zero _ hXx))
  have h5 : c 5 = 0 := by
    have hz : (2 * c 5) • xₚ ^ (n + 2) = 0 := by
      rw [← fibre_first_auxiliary n c, hE, map_zero]
    have he := (smul_eq_zero.mp hz).resolve_right hp
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  have h02 : c 0 + 2 * c 2 = 0 := by
    have hz : (c 0 + 2 * c 2) • xₚ ^ (n + 2) = 0 := by
      rw [← fibre_second_square n c, hF, map_zero]
    exact (smul_eq_zero.mp hz).resolve_right hp
  have h2 : c 2 = 0 := by
    have hz : c 2 • xₚ ^ (n + 3) = 0 := by
      rw [← fibre_multiply_second_negative n c, hm, map_zero]
    exact (smul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hXx)
  have h35 : c 3 + c 5 = 0 := by
    have hz : (c 3 + c 5) • (aₚ * xₚ ^ (n + 2)) = 0 := by
      rw [← fibre_multiply_first_negative n c, hm, map_zero]
    exact (smul_eq_zero.mp hz).resolve_right (mul_ne_zero hXa hp)
  have h0 : c 0 = 0 := by simpa only [h2, mul_zero, add_zero] using h02
  have h3 : c 3 = 0 := by simpa only [h5, add_zero] using h35
  have h4 : c 4 = 0 := by simpa only [h3, zero_add] using h34
  simp only [exchangeSecondYoungFibreCombination, h0, h1, h2, h3, h4, h5, zero_smul, add_zero]

/-- The actual symmetric joint highest fibre has zero intersection with the
kernel of partial multiplication. -/
theorem exchangeSecondYoung_symmetric_highest_kernel_eq_zero
    (n : ℕ) (w : Double)
    (hhom : ∀ i j, (exchangeDoubleCoordinate i j w).IsHomogeneous (n + 2))
    (hH₀ : ⁅exchangeH 0 1, w⁆ = 0)
    (hH₁ : ⁅exchangeH 1 0, w⁆ = ((n : ℂ) + 2) • w)
    (hsym : ∀ i j, exchangeDoubleCoordinate i j w = exchangeDoubleCoordinate j i w)
    (hE₀ : ⁅exchangeE 1, w⁆ = 0)
    (hE₁ : ⁅exchangeE 3, w⁆ = 0)
    (hm : exchangePartialMultiplication w = 0) : w = 0 := by
  obtain ⟨c, rfl⟩ := exchangeSecondYoungFibre_span n w hhom hH₀ hH₁ hsym
  exact exchangeSecondYoungFibreCombination_eq_zero n c hE₀ hE₁ hm

end ClassicalFPP.SectionFive
