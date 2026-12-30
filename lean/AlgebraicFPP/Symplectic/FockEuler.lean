import AlgebraicFPP.Symplectic.FockOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
open MvPolynomial Module
open scoped ComplexConjugate BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace ClassicalFPP.Oscillator

variable {σ : Type} [Fintype σ]
local notation "P" => MvPolynomial σ ℂ
local notation "M" => (σ →₀ ℕ)

/-- The Euler operator is the sum of the coordinate degree operators. -/
def euler (σ : Type) [Fintype σ] : Module.End ℂ (MvPolynomial σ ℂ) :=
  ∑ i, (create i * annihilate i : Module.End ℂ (MvPolynomial σ ℂ))

theorem euler_monomial (m : M) (z : ℂ) :
    euler σ (monomial m z) = ((∑ i, m i : ℕ) : ℂ) • monomial m z := by
  simp only [euler, LinearMap.sum_apply, Module.End.mul_apply, create_apply, annihilate_apply,
    X_mul_pderiv_monomial, ← Finset.sum_smul, Nat.cast_smul_eq_nsmul]

theorem coeff_euler (m : M) (p : P) :
    coeff m (euler σ p) = ((∑ i, m i : ℕ) : ℂ) * coeff m p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial n z =>
    rw [euler_monomial, coeff_smul, smul_eq_mul, coeff_monomial]
    split_ifs with h
    · subst n
      rfl
    simp only [mul_zero]

theorem degree_ne_zero {m : M} (h : m ≠ 0) : ((∑ i, m i : ℕ) : ℂ) ≠ 0 := by
  apply Nat.cast_ne_zero.mpr
  intro he
  apply h
  ext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Nat.zero_le (m i))).mp he i
    (Finset.mem_univ i)

/-- A subspace stable under the Euler operator contains the constant term
of each of its members. -/
theorem constant_mem (W : Submodule ℂ P) (stable : ∀ p ∈ W, euler σ p ∈ W)
    {p : P} (hp : p ∈ W) : C (coeff 0 p) ∈ W := by
  suffices ∀ s : Finset M, ∀ q ∈ W, q.support ⊆ insert 0 s → C (coeff 0 q) ∈ W from
    this p.support p hp (Finset.subset_insert _ _)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro q hq hs
    have e : C (coeff 0 q) = q := by
      ext m
      rw [coeff_C]
      by_cases h : m = 0
      · subst m
        simp
      simp only [if_neg (Ne.symm h)]
      exact (notMem_support_iff.mp (fun hm ↦ h (by simpa using hs hm))).symm
    rw [e]
    exact hq
  | @insert m s hm ih =>
    intro q hq hs
    by_cases he : m = 0
    · subst m
      exact ih q hq (by simpa only [Finset.insert_idem] using hs)
    let d : ℂ := ((∑ i, m i : ℕ) : ℂ)
    let r := q - d⁻¹ • euler σ q
    have hr : r ∈ W := W.sub_mem hq (W.smul_mem _ (stable q hq))
    have er (n : M) : coeff n r =
        coeff n q - d⁻¹ * (((∑ i, n i : ℕ) : ℂ) * coeff n q) := by
      unfold r
      rw [coeff_sub, coeff_smul, coeff_euler, smul_eq_mul]
    have hs' : r.support ⊆ insert 0 s := by
      intro n hn
      by_contra h
      apply mem_support_iff.mp hn
      rw [er]
      by_cases hnm : n = m
      · subst n
        rw [← mul_assoc, inv_mul_cancel₀ (show d ≠ 0 from degree_ne_zero he), one_mul, sub_self]
      have hnq : n ∉ q.support := by
        intro hnq
        rcases Finset.mem_insert.mp (hs hnq) with h0 | hm
        · exact h (Finset.mem_insert.mpr (Or.inl h0))
        exact h (Finset.mem_insert.mpr (Or.inr ((Finset.mem_insert.mp hm).resolve_left hnm)))
      rw [notMem_support_iff.mp hnq, mul_zero, mul_zero, sub_self]
    have eq : coeff 0 r = coeff 0 q := by simp [er]
    rw [← eq]
    exact ih r hr hs'

end ClassicalFPP.Oscillator
