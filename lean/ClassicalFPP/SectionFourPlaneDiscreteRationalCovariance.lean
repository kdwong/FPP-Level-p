import ClassicalFPP.SectionFourPlaneOrthogonalRelations

/-! Compatibility of the full rational orthogonal-plane coaction with
the existing discrete-series Cartan and ladder operators. -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix
local notation "V" => planeDiscreteCarrier

/-- The tensor product of an endomorphism with multiplication by a
coordinate function on the orthogonal group. -/
def planeDiscreteTensorOperator (A : Module.End ℂ V) (x : O) :
    Module.End ℂ (V ⊗[ℂ] O) :=
  TensorProduct.map A (LinearMap.mul ℂ O x)

@[simp] theorem planeDiscreteTensorOperator_tmul
    (A : Module.End ℂ V) (x y : O) (v : V) :
    planeDiscreteTensorOperator A x (v ⊗ₜ[ℂ] y) =
      A v ⊗ₜ[ℂ] (x * y) := by
  simp [planeDiscreteTensorOperator, LinearMap.mul_apply']

private theorem coact_positive (k n : ℕ) :
    planeDiscreteRationalCompactCoact k (planeDiscreteBasis true n) =
      planeDiscreteBasis true n ⊗ₜ[ℂ] ((M) 0 0 ^ (k + 2 * n)) +
      planeDiscreteBasis false n ⊗ₜ[ℂ] ((M) 1 0 ^ (k + 2 * n)) := by
  simpa [Fintype.sum_bool, planeOrthogonalPowerCoefficient, add_comm] using
    planeDiscreteRationalCompactCoact_basis k true n

private theorem coact_negative (k n : ℕ) :
    planeDiscreteRationalCompactCoact k (planeDiscreteBasis false n) =
      planeDiscreteBasis true n ⊗ₜ[ℂ] ((M) 0 1 ^ (k + 2 * n)) +
      planeDiscreteBasis false n ⊗ₜ[ℂ] ((M) 1 1 ^ (k + 2 * n)) := by
  simpa [Fintype.sum_bool, planeOrthogonalPowerCoefficient, add_comm] using
    planeDiscreteRationalCompactCoact_basis k false n

/-- Rational covariance of the compact Cartan operator, including the
component on which the determinant equals minus one. -/
theorem planeDiscreteRationalCompactCoact_H (k : ℕ) (hk : 0 < k) :
    (planeDiscreteRationalCompactCoact k).comp (planeDiscreteH k) =
      (planeDiscreteTensorOperator (planeDiscreteH k) (M).det).comp
        (planeDiscreteRationalCompactCoact k) := by
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ z
  rw [← Finsupp.smul_single_one (s, n) z, map_smul, map_smul]
  congr 1
  change planeDiscreteRationalCompactCoact k
      (planeDiscreteH k (planeDiscreteBasis s n)) =
    planeDiscreteTensorOperator (planeDiscreteH k) (M).det
      (planeDiscreteRationalCompactCoact k (planeDiscreteBasis s n))
  have hd : 0 < k + 2 * n := by omega
  rw [planeDiscreteH_basis, map_smul]
  cases s <;>
    simp only [coact_positive k, coact_negative k,
      planeDiscreteTensorOperator, map_add, TensorProduct.map_tmul,
      LinearMap.mul_apply', planeDiscreteH_basis,
      planeOrthogonalGenericMatrix_det_power (k + 2 * n) hd]
  all_goals simp only [planeDiscreteWeight, Bool.false_eq_true,
    if_false, if_true, smul_add,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
    TensorProduct.smul_tmul', TensorProduct.tmul_neg,
    ← TensorProduct.neg_tmul, neg_smul, neg_neg]

private theorem zero_mixed (i j : Fin 2) (r : ℕ) (hr : 0 < r) :
    (M) i j ^ 2 * (M) i j.rev ^ r = 0 :=
  planeOrthogonal_mixed_powers _ _ (by
    have h := planeOrthogonalGenericMatrix_row_product i
    fin_cases j
    · simpa using h
    · simpa [mul_comm] using h) 2 r (by omega) hr

private theorem partner_power (r : ℕ) (hr : 0 < r) (i j : Fin 2) :
    (M) i.rev j.rev ^ 2 * (M) i j ^ (r + 2) = (M) i j ^ r :=
  planeOrthogonalGenericMatrix_partner_power r hr i j

/-- Rational covariance of the raising operator. -/
theorem planeDiscreteRationalCompactCoact_E (k : ℕ) (hk : 0 < k) :
    (planeDiscreteRationalCompactCoact k).comp (planeDiscreteE k) =
      ((planeDiscreteTensorOperator (planeDiscreteE k) ((M) 0 0 ^ 2)) +
       (planeDiscreteTensorOperator (planeDiscreteF k) ((M) 1 0 ^ 2))).comp
        (planeDiscreteRationalCompactCoact k) := by
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ z
  rw [← Finsupp.smul_single_one (s, n) z, map_smul, map_smul]
  congr 1
  change planeDiscreteRationalCompactCoact k
      (planeDiscreteE k (planeDiscreteBasis s n)) =
    (planeDiscreteTensorOperator (planeDiscreteE k) ((M) 0 0 ^ 2) +
     planeDiscreteTensorOperator (planeDiscreteF k) ((M) 1 0 ^ 2))
      (planeDiscreteRationalCompactCoact k (planeDiscreteBasis s n))
  have hd : 0 < k + 2 * n := by omega
  have hnext : k + 2 * (n + 1) = (k + 2 * n) + 2 := by omega
  have hz₀ := zero_mixed 0 0 (k + 2 * n) hd
  have hz₁ := zero_mixed 1 0 (k + 2 * n) hd
  have hrev₀ : (0 : Fin 2).rev = 1 := by decide
  rw [hrev₀] at hz₀ hz₁
  cases s with
  | true =>
    have hc := planeOrthogonalGenericMatrix_column_product 0
    have hzero₀ := planeOrthogonal_mixed_powers ((M) 0 0) ((M) 1 0) hc 2 (k + 2 * n)
      (by omega) hd
    have hzero₁ := planeOrthogonal_mixed_powers ((M) 1 0) ((M) 0 0)
      (by simpa only [mul_comm] using hc) 2 (k + 2 * n) (by omega) hd
    have hpow (x : O) : x ^ (k + 2 * (n + 1)) = x ^ 2 * x ^ (k + 2 * n) := by
      rw [hnext, pow_add]
      exact mul_comm _ _
    rw [planeDiscreteE_positive, coact_positive k (n + 1), coact_positive k n]
    rw [hpow ((M) 0 0), hpow ((M) 1 0)]
    cases n <;>
      simp only [LinearMap.add_apply, map_add, planeDiscreteTensorOperator,
        TensorProduct.map_tmul, LinearMap.mul_apply',
        planeDiscreteE_positive k, planeDiscreteF_negative k,
        planeDiscreteF_positive_zero k, planeDiscreteF_positive_succ k,
        planeDiscreteE_negative_zero k, planeDiscreteE_negative_succ k,
        TensorProduct.smul_tmul', TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, Nat.mul_zero, Nat.add_zero,
        hzero₀, hzero₁, add_zero, zero_add]
  | false =>
    cases n with
    | zero =>
      rw [planeDiscreteE_negative_zero, map_zero, coact_negative k 0]
      simp [LinearMap.add_apply, planeDiscreteTensorOperator,
        TensorProduct.map_tmul, LinearMap.mul_apply',
        show (M) 0 0 ^ 2 * (M) 0 1 ^ k = 0 by simpa using hz₀,
        show (M) 1 0 ^ 2 * (M) 1 1 ^ k = 0 by simpa using hz₁]
    | succ n =>
      have hp₀ := partner_power (k + 2 * n) (by omega) 1 1
      have hp₁ := partner_power (k + 2 * n) (by omega) 0 1
      have hrev₁ : (1 : Fin 2).rev = 0 := by decide
      rw [hrev₁] at hp₀
      rw [hrev₀, hrev₁] at hp₁
      rw [planeDiscreteE_negative_succ, map_smul, coact_negative k n,
        coact_negative k (n + 1)]
      simp only [LinearMap.add_apply, map_add, planeDiscreteTensorOperator,
        TensorProduct.map_tmul, LinearMap.mul_apply',
        planeDiscreteE_negative_succ k, planeDiscreteE_positive k,
        planeDiscreteF_negative k, planeDiscreteF_positive_succ k,
        show k + 2 * (n + 1) = (k + 2 * n) + 2 by omega,
        smul_add]
      rw [show (M) 0 0 ^ 2 * (M) 0 1 ^ (k + 2 * n + 2) = 0 by
        simpa only [show k + 2 * (n + 1) = k + 2 * n + 2 by omega] using hz₀,
        show (M) 1 0 ^ 2 * (M) 1 1 ^ (k + 2 * n + 2) = 0 by
        simpa only [show k + 2 * (n + 1) = k + 2 * n + 2 by omega] using hz₁,
        hp₀, hp₁]
      simp only [TensorProduct.tmul_zero, zero_add, add_zero,
        TensorProduct.smul_tmul']

/-- Rational covariance of the lowering operator. -/
theorem planeDiscreteRationalCompactCoact_F (k : ℕ) (hk : 0 < k) :
    (planeDiscreteRationalCompactCoact k).comp (planeDiscreteF k) =
      ((planeDiscreteTensorOperator (planeDiscreteE k) ((M) 0 1 ^ 2)) +
       (planeDiscreteTensorOperator (planeDiscreteF k) ((M) 1 1 ^ 2))).comp
        (planeDiscreteRationalCompactCoact k) := by
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ z
  rw [← Finsupp.smul_single_one (s, n) z, map_smul, map_smul]
  congr 1
  change planeDiscreteRationalCompactCoact k
      (planeDiscreteF k (planeDiscreteBasis s n)) =
    (planeDiscreteTensorOperator (planeDiscreteE k) ((M) 0 1 ^ 2) +
     planeDiscreteTensorOperator (planeDiscreteF k) ((M) 1 1 ^ 2))
      (planeDiscreteRationalCompactCoact k (planeDiscreteBasis s n))
  have hd : 0 < k + 2 * n := by omega
  have hnext : k + 2 * (n + 1) = (k + 2 * n) + 2 := by omega
  have hrev₀ : (0 : Fin 2).rev = 1 := by decide
  have hrev₁ : (1 : Fin 2).rev = 0 := by decide
  have hz₀ := zero_mixed 0 1 (k + 2 * n) hd
  have hz₁ := zero_mixed 1 1 (k + 2 * n) hd
  rw [hrev₁] at hz₀ hz₁
  cases s with
  | false =>
    have hc := planeOrthogonalGenericMatrix_column_product 1
    have hzero₀ := planeOrthogonal_mixed_powers ((M) 0 1) ((M) 1 1) hc
      2 (k + 2 * n) (by omega) hd
    have hzero₁ := planeOrthogonal_mixed_powers ((M) 1 1) ((M) 0 1)
      (by simpa only [mul_comm] using hc) 2 (k + 2 * n) (by omega) hd
    have hpow (x : O) : x ^ (k + 2 * (n + 1)) = x ^ 2 * x ^ (k + 2 * n) := by
      rw [hnext, pow_add]
      exact mul_comm _ _
    rw [planeDiscreteF_negative, coact_negative k (n + 1), coact_negative k n]
    rw [hpow ((M) 0 1), hpow ((M) 1 1)]
    cases n <;>
      simp only [LinearMap.add_apply, map_add, planeDiscreteTensorOperator,
        TensorProduct.map_tmul, LinearMap.mul_apply',
        planeDiscreteE_positive k, planeDiscreteF_negative k,
        planeDiscreteF_positive_zero k, planeDiscreteF_positive_succ k,
        planeDiscreteE_negative_zero k, planeDiscreteE_negative_succ k,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        Nat.mul_zero, hzero₀, hzero₁, add_zero, zero_add]
  | true =>
    cases n with
    | zero =>
      rw [planeDiscreteF_positive_zero, map_zero, coact_positive k 0]
      simp [LinearMap.add_apply, planeDiscreteTensorOperator,
        TensorProduct.map_tmul,
        show (M) 0 1 ^ 2 * (M) 0 0 ^ k = 0 by simpa using hz₀,
        show (M) 1 1 ^ 2 * (M) 1 0 ^ k = 0 by simpa using hz₁]
    | succ n =>
      have hp₀ := partner_power (k + 2 * n) (by omega) 1 0
      have hp₁ := partner_power (k + 2 * n) (by omega) 0 0
      rw [hrev₁, hrev₀] at hp₀
      rw [hrev₀] at hp₁
      rw [planeDiscreteF_positive_succ, map_smul, coact_positive k n,
        coact_positive k (n + 1)]
      simp only [LinearMap.add_apply, map_add, planeDiscreteTensorOperator,
        TensorProduct.map_tmul, LinearMap.mul_apply',
        planeDiscreteE_negative_succ k, planeDiscreteE_positive k,
        planeDiscreteF_negative k, planeDiscreteF_positive_succ k,
        show k + 2 * (n + 1) = (k + 2 * n) + 2 by omega,
        smul_add]
      rw [show (M) 0 1 ^ 2 * (M) 0 0 ^ (k + 2 * n + 2) = 0 by
        simpa only [show k + 2 * (n + 1) = k + 2 * n + 2 by omega] using hz₀,
        show (M) 1 1 ^ 2 * (M) 1 0 ^ (k + 2 * n + 2) = 0 by
        simpa only [show k + 2 * (n + 1) = k + 2 * n + 2 by omega] using hz₁,
        hp₀, hp₁]
      simp only [TensorProduct.tmul_zero, zero_add, add_zero,
        TensorProduct.smul_tmul']

end ClassicalFPP.SectionFour.RealPlane
