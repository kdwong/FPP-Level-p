import AlgebraicFPP.Symplectic.FockOperators

/-! The positive Hermitian form with mutually orthogonal monomials. -/

noncomputable section
open MvPolynomial Module
open scoped ComplexConjugate BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ClassicalFPP.Oscillator

variable {σ : Type} [Fintype σ]
local notation "P" => MvPolynomial σ ℂ
local notation "M" => (σ →₀ ℕ)

/-- The squared norm of a monomial in the native coordinates of Section 4
is its multi-index factorial divided by two to the power of its degree. -/
def mass (m : M) : ℝ := ∏ i, (1 / 2 : ℝ) ^ m i * (m i).factorial

theorem mass_pos (m : M) : 0 < mass m :=
  Finset.prod_pos fun i _ ↦ mul_pos (pow_pos (by norm_num) _)
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem mass_succ (m : M) (i : σ) :
    mass (m + Finsupp.single i 1) = (1/2 : ℝ) * (m i + 1) * mass m := by
  unfold mass
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ (1/2 : ℝ) ^ m j * (m j).factorial) (Finset.mem_univ i)]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, pow_succ]
  rw [show (∏ j ∈ Finset.univ.erase i, (1/2 : ℝ) ^ (m j + Finsupp.single i 1 j) *
      (m j + Finsupp.single i 1 j).factorial) =
      ∏ j ∈ Finset.univ.erase i, (1/2 : ℝ) ^ m j * (m j).factorial from by
        apply Finset.prod_congr rfl
        intro j hj
        rw [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, add_zero]]
  push_cast
  ring

private def functional (p : P) : P →ₗ[ℂ] ℂ :=
  ∑ m ∈ p.support, (conj (coeff m p) * (mass m : ℂ)) • lcoeff ℂ m

private theorem enlarge (p : P) {s : Finset M} (h : p.support ⊆ s) :
    functional p = ∑ m ∈ s, (conj (coeff m p) * (mass m : ℂ)) • lcoeff ℂ m := by
  refine Finset.sum_subset h ?_
  intro m _ hm
  rw [notMem_support_iff.mp hm, map_zero, zero_mul, zero_smul]

/-- The polynomial Hermitian form, conjugate linear in the first variable. -/
def form : P →ₗ⋆[ℂ] P →ₗ[ℂ] ℂ where
  toFun := functional
  map_add' p q := by
    rw [enlarge (p + q) support_add, enlarge p (Finset.subset_union_left (s₂ := q.support)),
      enlarge q (Finset.subset_union_right (s₁ := p.support)), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [coeff_add, map_add, add_mul, add_smul]
  map_smul' c p := by
    rw [enlarge (c • p) support_smul, functional, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [coeff_smul, smul_eq_mul, map_mul, mul_assoc, mul_smul]

theorem monomial_form (m : M) (z : ℂ) (q : P) :
    form (monomial m z) q = conj z * (mass m : ℂ) * coeff m q := by
  change functional _ q = _
  rw [enlarge _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  rfl

theorem symmetry : (form (σ := σ)).IsSymm := by
  constructor
  intro p q
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => simp only [map_add, LinearMap.add_apply, hp, hr]
  | monomial m z =>
    induction q using MvPolynomial.induction_on' with
    | add p r hp hr => simp only [map_add, LinearMap.add_apply, hp, hr]
    | monomial n w =>
      change conj (form _ _) = _
      rw [monomial_form, monomial_form, coeff_monomial, coeff_monomial]
      by_cases h : m = n
      · subst n
        simp [mul_comm, mul_assoc]
      simp [h, Ne.symm h]

theorem form_pos (p : P) (hp : p ≠ 0) : 0 < (form p p).re := by
  have h : p.support.Nonempty := by
    by_contra he
    apply hp
    ext m
    rw [coeff_zero]
    exact notMem_support_iff.mp (fun hm ↦ he ⟨m,hm⟩)
  change 0 < (functional p p).re
  rw [functional, LinearMap.sum_apply, Complex.re_sum]
  apply Finset.sum_pos _ h
  intro m hm
  change 0 < (conj (coeff m p) * (mass m : ℂ) * coeff m p).re
  rw [mul_comm _ (coeff m p), ← mul_assoc, Complex.mul_conj]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact mul_pos (Complex.normSq_pos.mpr (mem_support_iff.mp hm)) (mass_pos m)

theorem create_adjoint (i : σ) (p q : P) :
    form (create i p) q = (1/2 : ℂ) * form p (annihilate i q) := by
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => simp only [map_add, LinearMap.add_apply, hp, hr, mul_add]
  | monomial m z =>
    rw [create_apply, X, monomial_mul, one_mul, add_comm (Finsupp.single i 1),
      monomial_form, monomial_form, annihilate_apply, coeff_pderiv, mass_succ]
    push_cast
    ring

theorem annihilate_adjoint (i : σ) (p q : P) :
    form (annihilate i p) q = 2 * form p (create i q) := by
  rw [← symmetry.eq q (annihilate i p), ← symmetry.eq (create i q) p, create_adjoint, map_mul,
    map_div₀, map_one, map_ofNat]
  ring

end ClassicalFPP.Oscillator
