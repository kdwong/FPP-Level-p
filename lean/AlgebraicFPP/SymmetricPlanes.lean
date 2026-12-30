import AlgebraicFPP.ExponentLabels
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Pairing exponents of the orthogonal fine parameter. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP.SectionSix

variable {I J : Type*} [Fintype I] [Fintype J] {c u : J → ℝ}

/-- At each nonzero compact label, the multiset of differences is
invariant under negation. The label zero is unrestricted. -/
def SymmetricDifferences (c u : J → ℝ) : Prop :=
  ∀ F : ℝ → ℝ → ℕ, (∀ t, F 0 t = 0) →
    (∑ j, F (c j) (u j)) = ∑ j, F (c j) (-u j)

theorem SymmetricDifferences.of_perm (σ : Equiv.Perm J) (hc : ∀ j, c (σ j) = c j)
    (hu : ∀ j, c j ≠ 0 → u (σ j) = -u j) : SymmetricDifferences c u := by
  intro F hF
  refine Fintype.sum_equiv σ.symm _ _ ?_
  intro j
  have he : c (σ.symm j) = c j := (hc _).symm.trans (by rw [σ.apply_symm_apply])
  rw [he]
  by_cases h : c j = 0
  · rw [h, hF, hF]
  have hs := hu (σ.symm j) (ne_of_eq_of_ne he h)
  rw [σ.apply_symm_apply] at hs
  rw [hs]

/-- For a nonzero label z, each positive difference uses two places.
The number of unpaired places at z is at most one. -/
private theorem count_positive (b : I → ℝ) (hs : SymmetricDifferences c u)
    (hm : ∀ z : ℝ, z ≠ 0 → (∑ j, if c j = z then (1 : ℕ) else 0) ≤
      2 * (∑ i, if b i = z then (1 : ℕ) else 0) + 1) (z : ℝ) :
    (∑ j, if c j ≠ 0 ∧ 0 < u j then (if c j = z then (1 : ℕ) else 0) else 0) ≤
      ∑ i, if b i = z then (1 : ℕ) else 0 := by
  let g (x t : ℝ) : ℕ := if x ≠ 0 ∧ 0 < t then (if x = z then 1 else 0) else 0
  change (∑ j, g (c j) (u j)) ≤ _
  by_cases hz : z = 0
  · have h₀ (x t : ℝ) : g x t = 0 := by
      by_cases hx : x = 0 <;> simp [g, hz, hx]
    simp [h₀]
  have H : (∑ j, g (c j) (u j)) + (∑ j, g (c j) (-u j)) ≤
      ∑ j, if c j = z then (1 : ℕ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    unfold g
    by_cases hp : 0 < u j
    · rw [if_neg (fun h : c j ≠ 0 ∧ 0 < -u j ↦ (not_lt.mpr (neg_nonpos.mpr hp.le)) h.2), add_zero]
      split <;> simp
    · rw [if_neg (fun h ↦ hp h.2), zero_add]
      split <;> simp
  rw [← hs g (by simp [g])] at H
  have := hm z hz
  omega

/-- Write the nonzero differences at the nonzero labels as pairs
of opposite real exponents. A zero exponent records a coincident
pair. Multiplicities are retained at every label. -/
theorem SymmetricDifferences.planes (hs : SymmetricDifferences c u) (b : I → ℝ)
    (hm : ∀ z : ℝ, z ≠ 0 → (∑ j, if c j = z then (1 : ℕ) else 0) ≤
      2 * (∑ i, if b i = z then (1 : ℕ) else 0) + 1) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ F : ℝ → ℝ → ℕ, (∀ x, F x 0 = 0) →
      (∑ i, (F (b i) (y i) + F (b i) (-y i))) =
        ∑ j, if c j = 0 then 0 else F (c j) (u j) := by
  obtain ⟨y, hy, eq⟩ := assign_exponents c u (fun j ↦ c j ≠ 0 ∧ 0 < u j)
    (fun _ hj ↦ hj.2.le) b (count_positive b hs hm)
  refine ⟨y, hy, fun F hF ↦ ?_⟩
  let g (x t : ℝ) : ℕ := if x ≠ 0 ∧ 0 < t then F x (-t) else 0
  have he := eq (fun x t ↦ F x t + F x (-t)) (by simp [hF])
  rw [he]
  have hadd (x t : ℝ) :
      (if x ≠ 0 ∧ 0 < t then F x t + F x (-t) else 0) =
      (if x ≠ 0 ∧ 0 < t then F x t else 0) + g x t := by
    unfold g
    split <;> simp
  simp_rw [hadd]
  rw [Finset.sum_add_distrib, hs g (by simp [g]), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : c j = 0
  · simp [h, g]
  rcases lt_trichotomy (u j) 0 with hlt | heq | hgt
  · simp [g, h, not_lt.mpr hlt.le, neg_pos.mpr hlt]
  · simp [g, heq, hF]
  · simp [g, h, hgt, not_lt.mpr (neg_nonpos.mpr hgt.le)]

end ClassicalFPP.SectionSix
