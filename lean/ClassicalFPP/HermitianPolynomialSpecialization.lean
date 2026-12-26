import ClassicalFPP.HermitianRestriction
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff

noncomputable section

namespace ClassicalFPP

open Polynomial

private theorem exists_polynomial_eval_bound (p : ℝ[X]) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, 0 ≤ t → t ≤ 1 → |p.eval t| ≤ M := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨A, hA, hf⟩ := hf
    obtain ⟨B, hB, hg⟩ := hg
    refine ⟨A + B, add_nonneg hA hB, fun t ht ht' ↦ ?_⟩
    rw [eval_add]
    exact (abs_add_le _ _).trans (add_le_add (hf t ht ht') (hg t ht ht'))
  | monomial n a =>
    refine ⟨|a|, abs_nonneg a, fun t ht ht' ↦ ?_⟩
    rw [eval_monomial, abs_mul, abs_of_nonneg (pow_nonneg ht n)]
    exact mul_le_of_le_one_right (abs_nonneg a) (pow_le_one₀ ht ht')

/-- Nonnegative values at arbitrarily small positive arguments force a nonnegative constant term. -/
theorem polynomial_eval_zero_nonnegative (p : ℝ[X])
    (h : ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ 0 ≤ p.eval t) :
    0 ≤ p.eval 0 := by
  by_contra! h₀
  have hx : X ∣ p - C (p.eval 0) := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_C, sub_self]
  obtain ⟨q, hq⟩ := hx
  obtain ⟨M, hM, hb⟩ := exists_polynomial_eval_bound q
  have hM' : 0 < M + 1 := by positivity
  let ε := min 1 (-p.eval 0 / (M + 1))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos (neg_pos.mpr h₀) hM')
  obtain ⟨t, ht, hlt, hpt⟩ := h ε hε
  have ht₁ : t ≤ 1 := hlt.le.trans (min_le_left _ _)
  have htM : t * (M + 1) < -p.eval 0 :=
    (lt_div_iff₀ hM').mp (hlt.trans_le (min_le_right _ _))
  have hev := congrArg (eval t) hq
  rw [eval_sub, eval_C, eval_mul, eval_X] at hev
  have hbound := mul_le_mul_of_nonneg_left ((le_abs_self (q.eval t)).trans (hb t ht.le ht₁)) ht.le
  linarith

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A nondegenerate Hermitian specialization is positive definite when every diagonal
entry admits a polynomial family with nonnegative values arbitrarily close to the parameter. -/
theorem positive_of_polynomial_specialization (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hs : b.IsSymm) (hb : b.Nondegenerate)
    (h : ∀ v : V, ∃ p : ℝ[X], p.eval 0 = (b v v).re ∧
      ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ 0 ≤ p.eval t) :
    ∀ v, v ≠ 0 → 0 < (b v v).re :=
  positive_of_nonnegative b hs hb fun v ↦ by
    obtain ⟨p, h₀, hp⟩ := h v
    exact h₀ ▸ polynomial_eval_zero_nonnegative p hp

end ClassicalFPP

