import ClassicalFPP.SectionFourTrivialAlgebraicRankOne
import Mathlib.Analysis.Analytic.Constructions

/-! Normalized rank-one intertwining operators on all compact weights. -/

noncomputable section
open Finsupp
set_option autoImplicit false
namespace ClassicalFPP.SectionFour.RankOne

local notation "V" => (ℤ →₀ ℂ)
local notation "e" => rankOneCompactWeightVector

/-- The factor at the crossing from weight 1 to weight -1 in the odd
series is the continued value -1, also at parameter zero. -/
def factor (d : ℤ) (z : ℂ) : ℂ :=
  if d = 0 then -1 else ((d : ℂ) - z) / ((d : ℂ) + z)

private theorem denom_ne_zero {d : ℤ} {z : ℂ} (hd : 0 < d) (hz : 0 ≤ z.re) :
    (d : ℂ) + z ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp only [Complex.add_re, Complex.intCast_re, Complex.zero_re] at h'
  exact (add_pos_of_pos_of_nonneg (show (0 : ℝ) < d by exact_mod_cast hd) hz).ne' h'

private theorem factor_mul {d : ℤ} {z : ℂ} (hd : 0 ≤ d) (hz : 0 ≤ z.re) :
    ((d : ℂ) + z) * factor d z = (d : ℂ) - z := by
  rcases hd.eq_or_lt with h | h
  · subst d
    simp [factor]
  · rw [factor, if_neg h.ne', mul_div_cancel₀ _ (denom_ne_zero h hz)]

private theorem factor_analytic {z : ℂ} (hz : 0 ≤ z.re) (d : ℤ) (hd : 0 ≤ d) :
    AnalyticAt ℂ (fun w ↦ factor d w) z := by
  rcases hd.eq_or_lt with h | h
  · subst d
    simpa [factor] using (analyticAt_const (𝕜 := ℂ) (x := z) (v := (-1 : ℂ)))
  · simp only [factor, if_neg h.ne']
    exact (analyticAt_const.sub analyticAt_id).div (analyticAt_const.add analyticAt_id)
      (denom_ne_zero h hz)

def product (a : ℤ) (z : ℂ) (n : ℕ) : ℂ :=
  ∏ i ∈ Finset.range n, factor (a + 2 * i + 1) z

/-- The eigenvalue on compact weight a + 2r. -/
def eigenvalue (a : ℤ) (z : ℂ) : ℤ → ℂ
  | .ofNat n => product a z n
  | .negSucc n => product (-a) z (n + 1)

@[simp] theorem eigenvalue_zero (a : ℤ) (z : ℂ) : eigenvalue a z 0 = 1 := by
  change product a z 0 = 1
  simp [product]

private theorem value_nat (a : ℤ) (z : ℂ) (n : ℕ) :
    eigenvalue a z (n : ℤ) = product a z n := rfl

private theorem value_neg (a : ℤ) (z : ℂ) (n : ℕ) :
    eigenvalue a z (-(n : ℤ)) = product (-a) z n := by
  cases n with
  | zero => simp [product]
  | succ n => rfl

private theorem analytic_product (a : ℤ) (ha : -1 ≤ a) (n : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    AnalyticAt ℂ (fun u ↦ product a u n) z :=
  Finset.analyticAt_fun_prod (f := fun i : ℕ ↦ factor (a + 2 * (i : ℤ) + 1))
    (Finset.range n) (fun i _ ↦ factor_analytic hz _ (by omega))

theorem eigenvalue_analytic (a : ℤ) (ha : 0 ≤ a ∧ a ≤ 1) (r : ℤ) {z : ℂ} (hz : 0 ≤ z.re) :
    AnalyticAt ℂ (fun u ↦ eigenvalue a u r) z := by
  cases r with
  | ofNat n => exact analytic_product a (by omega) n hz
  | negSucc n => exact analytic_product (-a) (by omega) (n + 1) hz

private theorem product_step (a : ℤ) (ha : -1 ≤ a) (n : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    (z + ((a + 2 * n : ℤ) : ℂ) + 1) * product a z (n + 1) =
      (-z + ((a + 2 * n : ℤ) : ℂ) + 1) * product a z n := by
  have h := factor_mul (d := a + 2 * n + 1) (by omega) hz
  unfold product
  rw [Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range n, _), ← mul_assoc,
    show z + ((a + 2 * n : ℤ) : ℂ) + 1 = ((a + 2 * n + 1 : ℤ) : ℂ) + z by push_cast; ring, h]
  push_cast
  ring

theorem eigenvalue_step (a : ℤ) (ha : 0 ≤ a ∧ a ≤ 1) {z : ℂ} (hz : 0 ≤ z.re) (r : ℤ) :
    (z + ((a + 2 * r : ℤ) : ℂ) + 1) * eigenvalue a z (r + 1) =
      (-z + ((a + 2 * r : ℤ) : ℂ) + 1) * eigenvalue a z r := by
  rcases le_total 0 r with h | h
  · lift r to ℕ using h
    exact product_step a (by omega) r hz
  · rcases h.eq_or_lt with rfl | h
    · exact product_step a (by omega) 0 hz
    obtain ⟨n, hn⟩ : ∃ n : ℕ, r = -((n + 1 : ℕ) : ℤ) := ⟨(-r - 1).toNat, by omega⟩
    rw [show r + 1 = -(n : ℤ) by omega, hn, value_neg, value_neg]
    have H := product_step (-a) (by omega) n hz
    push_cast at H ⊢
    linear_combination H

/-- The normalized operator from parameter z to parameter -z. -/
def operator (a : ℤ) (z : ℂ) : V →ₗ[ℂ] V :=
  Finsupp.linearCombination ℂ fun r ↦ eigenvalue a z r • e r

@[simp] theorem operator_apply (a : ℤ) (z : ℂ) (r : ℤ) :
    operator a z (e r) = eigenvalue a z r • e r := by
  simp [operator, rankOneCompactWeightVector]

@[simp] theorem normalized (a : ℤ) (z : ℂ) : operator a z (e 0) = e 0 := by simp

theorem intertwines (a : ℤ) (ha : 0 ≤ a ∧ a ≤ 1) {z : ℂ} (hz : 0 ≤ z.re) :
    (operator a z).comp (rankOneCompactRaise a z) =
      (rankOneCompactRaise a (-z)).comp (operator a z) ∧
    (operator a z).comp (rankOneCompactLower a z) =
      (rankOneCompactLower a (-z)).comp (operator a z) ∧
    (operator a z).comp (rankOneCompactCartan a) =
      (rankOneCompactCartan a).comp (operator a z) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Finsupp.lhom_ext' <;> intro r <;> apply LinearMap.ext_ring
  · change operator a z (rankOneCompactRaise a z (e r)) =
      rankOneCompactRaise a (-z) (operator a z (e r))
    rw [rankOneCompactRaise_weightVector, map_smul, operator_apply, operator_apply, map_smul,
      rankOneCompactRaise_weightVector, smul_smul, smul_smul]
    congr 1
    linear_combination (1 / 2 : ℂ) * eigenvalue_step a ha hz r
  · change operator a z (rankOneCompactLower a z (e r)) =
      rankOneCompactLower a (-z) (operator a z (e r))
    rw [rankOneCompactLower_weightVector, map_smul, operator_apply, operator_apply, map_smul,
      rankOneCompactLower_weightVector, smul_smul, smul_smul]
    congr 1
    have H := eigenvalue_step a ha hz (r - 1)
    rw [sub_add_cancel] at H
    push_cast at H ⊢
    linear_combination (1 / 2 : ℂ) * H
  · change operator a z (rankOneCompactCartan a (e r)) =
      rankOneCompactCartan a (operator a z (e r))
    simp only [rankOneCompactCartan_weightVector, map_smul, operator_apply, smul_smul, mul_comm]

theorem unique_positive (a : ℤ) (ha : 0 ≤ a ∧ a ≤ 1) (u : ℝ) (hu : 0 < u)
    (T : V →ₗ[ℂ] V) (h₀ : T (e 0) = e 0)
    (hE : T.comp (rankOneCompactRaise a u) = (rankOneCompactRaise a (-(u : ℂ))).comp T)
    (hF : T.comp (rankOneCompactLower a u) = (rankOneCompactLower a (-(u : ℂ))).comp T) :
    T = operator a u := by
  obtain ⟨h₁, h₂, _⟩ := intertwines a ha (z := (u : ℂ)) hu.le
  exact rankOneCompact_hom_eq_of_lowest a ha u hu _ _ T (operator a u)
    hE h₁ hF h₂ (h₀.trans (normalized a u).symm)

/-- Regular parameters for the weight factors of the given parity. -/
def Regular (a : ℤ) (z : ℂ) : Prop :=
  ∀ d : ℤ, 0 < d → d % 2 ≠ a % 2 → (d : ℂ) + z ≠ 0

theorem regular_of_nonneg (a : ℤ) {z : ℂ} (hz : 0 ≤ z.re) : Regular a z :=
  fun _ hd _ ↦ denom_ne_zero hd hz

private theorem product_cancel {a : ℤ} (ha : -1 ≤ a) {z : ℂ} (h : Regular a z)
    (h' : Regular a (-z)) (n : ℕ) : product a z n * product a (-z) n = 1 := by
  unfold product
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  let d : ℤ := a + 2 * i + 1
  change factor d z * factor d (-z) = 1
  by_cases hd : d = 0
  · simp [factor, hd]
  have hp : 0 < d := by omega
  have hpar : d % 2 ≠ a % 2 := by omega
  have h₁ := h d hp hpar
  have h₂ : (d : ℂ) - z ≠ 0 := h' d hp hpar
  simp only [factor, if_neg hd, sub_neg_eq_add, ← sub_eq_add_neg]
  field_simp

theorem eigenvalue_cancel (a : ℤ) (ha : 0 ≤ a ∧ a ≤ 1) {z : ℂ} (h : Regular a z)
    (h' : Regular a (-z)) (r : ℤ) : eigenvalue a z r * eigenvalue a (-z) r = 1 := by
  cases r with
  | ofNat n => exact product_cancel (by omega) h h' n
  | negSucc n =>
    exact product_cancel (a := -a) (by omega) (z := z)
      (fun d hd hp ↦ h d hd (by omega)) (fun d hd hp ↦ h' d hd (by omega)) (n+1)

/-- The two opposite regular normalized operators compose to the identity. -/
theorem composition (a : ℤ) (ha : 0 ≤ a ∧ a ≤ 1) {z : ℂ} (h : Regular a z)
    (h' : Regular a (-z)) : (operator a (-z)).comp (operator a z) = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro r
  apply LinearMap.ext_ring
  change operator a (-z) (operator a z (e r)) = e r
  rw [operator_apply, map_smul, operator_apply, smul_smul, eigenvalue_cancel a ha h h', one_smul]

private theorem prod_zero (a : ℤ) (ha : 0 ≤ a) (n : ℕ) : product a 0 n = 1 := by
  apply Finset.prod_eq_one
  intro i _
  have h : (a + 2 * (i : ℤ) + 1 : ℤ) ≠ 0 := by omega
  simp only [factor, if_neg h, sub_zero, add_zero]
  exact div_self (Int.cast_ne_zero.mpr h)

theorem even_at_zero (r : ℤ) : operator 0 0 (e r) = e r := by
  rw [operator_apply]
  cases r with
  | ofNat n => rw [eigenvalue, prod_zero 0 le_rfl, one_smul]
  | negSucc n => rw [eigenvalue, prod_zero _ (by norm_num), one_smul]

theorem odd_at_zero (r : ℤ) :
    operator 1 0 (e r) = if 0 ≤ r then e r else -e r := by
  rw [operator_apply]
  cases r with
  | ofNat n => rw [if_pos (show 0 ≤ Int.ofNat n from Int.natCast_nonneg n), eigenvalue, prod_zero 1 (by decide), one_smul]
  | negSucc n =>
    have h : product (-1) 0 (n + 1) = -1 := by
      induction n with
      | zero => simp [product, factor]
      | succ n ih =>
        unfold product at *
        rw [Finset.prod_range_succ, ih]
        have h : (-1 + 2 * ((n + 1 : ℕ) : ℤ) + 1 : ℤ) ≠ 0 := by omega
        simp only [factor, if_neg h, sub_zero, add_zero]
        rw [div_self (show (((-1 + 2 * ((n + 1 : ℕ) : ℤ) + 1 : ℤ) : ℂ)) ≠ 0 from Int.cast_ne_zero.mpr h), mul_one]
    rw [if_neg (by omega), eigenvalue, h, neg_one_smul]

end ClassicalFPP.SectionFour.RankOne

