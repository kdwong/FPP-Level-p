import ClassicalFPP.SpinEndNorm
import Mathlib.Tactic.Ring

/-! Lemma 7.4. The two SU(2) strings in an exchange and the two weights
of odd spin on the paired circle. We keep signed integral coordinates
for the exchange and double both half-integral weights at an end. -/

noncomputable section
set_option autoImplicit false
namespace ClassicalFPP.SectionSeven

/-- The two root strings of the compact type (A,B) contain the
torus weight (p,q). A string of highest weight n has weights n-2j
for 0 ≤ j ≤ n. -/
def ExchangeWeight (A B p q : ℤ) : Prop :=
  |p + q| ≤ A + B ∧ |p - q| ≤ A - B ∧
  (A + B - p - q) % 2 = 0 ∧ (A - B - p + q) % 2 = 0

variable {A B p q L K : ℤ}

theorem exchange_strings :
    ExchangeWeight A B p q ↔
      ∃ i j : ℕ, (i : ℤ) ≤ A + B ∧ (j : ℤ) ≤ A - B ∧
        p + q = A + B - 2 * i ∧ p - q = A - B - 2 * j := by
  simp only [ExchangeWeight, abs_le]
  constructor
  · rintro ⟨_, _, _, _⟩
    exact ⟨((A + B - p - q) / 2).toNat, ((A - B - p + q) / 2).toNat, by omega⟩
  rintro ⟨i, j, _, _, _, _⟩
  omega

theorem exchange_unique_position {i j i' j' : ℕ}
    (h : p + q = A + B - 2 * i) (g : p - q = A - B - 2 * j)
    (h' : p + q = A + B - 2 * i') (g' : p - q = A - B - 2 * j') :
    i = i' ∧ j = j' := by omega

theorem ExchangeWeight.opposite :
    ExchangeWeight A (-B) p (-q) ↔ ExchangeWeight A B p q := by
  simp only [ExchangeWeight, abs_le]
  omega

/-- On both local types only the initial fibre degree occurs, with
the prescribed relative orientation. -/
theorem exchange_fibre (hL : K ≤ L) (hK : 2 ≤ K)
    (T : (A = L ∧ B = K) ∨ (A = L + 1 ∧ B = K - 1))
    {i j : ℕ} (hp : p = L + 2 * i) (hq : |q| = K + 2 * j) :
    ExchangeWeight A B p q ↔ i = 0 ∧ j = 0 ∧ q = K := by
  simp only [ExchangeWeight, abs_le]
  rcases le_total 0 q with h | h
  · rw [abs_of_nonneg h] at hq
    omega
  rw [abs_of_nonpos h] at hq
  omega

theorem exchange_weights (h : ExchangeWeight A B p q) :
    |p| ≤ A ∧ |q| ≤ A ∧ |p| + |q| ≤ A + |B| ∧ (A + |B| - |p| - |q|) % 2 = 0 := by
  simp only [ExchangeWeight, abs_le] at h
  simp only [abs_eq_max_neg]
  omega

/-- The excess comes from two independently nonnegative SU(2) string
excesses and the linear shift 4(A-L). -/
theorem exchange_lowest (h : ExchangeWeight A B p q)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hp : L ≤ |p|) (hq : K ≤ |q|) :
    (L + 2) ^ 2 + K ^ 2 ≤ (A + 2) ^ 2 + B ^ 2 ∧
    ((L + 2) ^ 2 + K ^ 2 = (A + 2) ^ 2 + B ^ 2 →
      A = L ∧ |B| = K ∧ |p| = L ∧ |q| = K) := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) h.1 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h.2.1 2
  rw [sq_abs] at h₁ h₂
  have ha := (hp.trans (exchange_weights h).1)
  have hp' := pow_le_pow_left₀ hL hp 2
  have hq' := pow_le_pow_left₀ hK hq 2
  rw [sq_abs] at hp' hq'
  refine ⟨by nlinarith, fun he ↦ ?_⟩
  have eq : A = L := by nlinarith
  have ep : |p| = L := by linarith [(exchange_weights h).1]
  have eb : |B| = K := by
    have hb : |B| ^ 2 = K ^ 2 := by rw [sq_abs]; nlinarith
    nlinarith [abs_nonneg B]
  have eq' : |q| = K := by
    have hq'' : |q| ^ 2 = K ^ 2 := by rw [sq_abs]; nlinarith
    nlinarith
  exact ⟨eq, eb, ep, eq'⟩

/-- At the two adjacent even weights, the prescribed odd-spin sign
and the initial discrete-series weight are forced. -/
theorem end_fibre {k : ℕ} (hk : 2 ≤ k) {w σ : ℤ}
    (hw : w = 2 * k - 1 ∨ w = 2 * k + 1) (hs : |σ| = 1) (a : ℕ) :
    |w + σ| = 2 * ((k : ℤ) + 2 * a) ↔ a = 0 ∧ σ = 2 * k - w := by
  simp only [abs_eq_max_neg] at *
  omega

/-- A first-coordinate excess a allows an odd-circle weight of
absolute value at most a+1/2. This forces the shifted norm bound. -/
theorem end_lowest {b k : ℕ} (hk : 2 ≤ k) (hkb : k ≤ 2 * b + 1)
    (a : ℕ) (w σ N N₀ : ℝ) (hs : |σ| ≤ a + (1 / 2 : ℝ))
    (hf : (k : ℝ) ≤ |w + σ|)
    (hn : (a : ℝ) * (4 * b - 1 + a) ≤ N - N₀) :
    ((k : ℝ) - 1 / 2) ^ 2 + N₀ ≤ w ^ 2 + N := by
  have h := SpinClifford.twoPlane_end_norm_minimum b k a (by omega) hk hkb
  have he : max ((k : ℝ) - 1 / 2 - a) 0 ≤ |w| :=
    max_le (by linarith [abs_add_le w σ]) (abs_nonneg w)
  have hw := pow_le_pow_left₀ (le_max_right _ _) he 2
  rw [sq_abs] at hw
  linarith

end ClassicalFPP.SectionSeven
