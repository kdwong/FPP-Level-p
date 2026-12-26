import ClassicalFPP.SectionFourDeformation
import ClassicalFPP.SymplecticSpectralGap

/-! Numerical bounds and local weight inequalities in Proposition 5.3. -/

noncomputable section

namespace ClassicalFPP.SectionFive

/-- The compact Casimir in the normalization of the unit four-sphere. -/
def exchangeCasimir (A B : ℝ) : ℝ := (A * (A + 4) + B * (B + 2)) / 2

theorem exchange_constants (l : ℝ) :
    (exchangeCasimir (l + 1) 1 - exchangeCasimir l 0) / 2 = (l + 4) / 2 ∧
      (exchangeCasimir (l + 1) 0 - exchangeCasimir l 1) / 2 = (l + 1) / 2 := by
  constructor <;> dsimp [exchangeCasimir] <;> ring

/-- The displayed interlacing and degree inequalities leave exactly the
lowest exchange type and the additional type in the first row of the table. -/
theorem weight_zero_exchange_types {A B l : ℕ}
    (h₁ : l ≤ A + B) (h₂ : A + B ≤ l + 2)
    (h₃ : l ≤ A - B) (h₄ : A - B ≤ l) (hAB : B ≤ A)
    (hpar : (A + B) % 2 = l % 2) :
    (A = l ∧ B = 0) ∨ (A = l + 1 ∧ B = 1) := by omega

/-- With a weight-one moving line and negative small-row degree change,
the local exchange has only the two types in the second row of the table. -/
theorem weight_one_exchange_types {A B l : ℕ} (hl : 1 ≤ l)
    (h₁ : 1 + l ≤ A + B) (h₂ : A + B ≤ 1 + l)
    (h₃ : l - 1 ≤ A - B) (h₄ : A - B ≤ 1 + l) (hAB : B ≤ A) :
    (A = l ∧ B = 1) ∨ (A = l + 1 ∧ B = 0) := by omega

theorem end_types {k b : ℕ} {ε : ℤ} (hk : k ≤ 1)
    (hε : ε = -1 ∨ ε = 1) (hb : (b : ℤ) = k - 1 ∨ b = k + 1)
    (hdegree : (b : ℤ) ≤ k + ε) :
    (k = 0 ∧ ε = 1 ∧ b = 1) ∨ (k = 1 ∧ b = 0) ∨ (k = 1 ∧ ε = 1 ∧ b = 2) := by omega

/-- Every active wall for a moving weight-zero line is avoided on the
entire ray, including a fixed exponent of either sign. -/
theorem moving_weight_zero_bounds {ℓ x y l v : ℝ} {m : ℕ}
    (hx : ℓ + 3 / 2 < x) (hm : (m : ℝ) ≤ ℓ)
    (hy : |y| + (l + 1) / 2 ≤ ℓ) (hv : 0 ≤ v) :
    (m : ℝ) + 3 / 2 < x + v ∧
      (l + 4) / 2 < x + v - y ∧ (l + 4) / 2 < x + v + y := by
  have h := quaternionic_exchange_bounds hy hx hv
  constructor
  · linarith
  · exact ⟨by linarith [lt_of_lt_of_le h (min_le_left _ _)],
      by linarith [lt_of_lt_of_le h (min_le_right _ _)]⟩

theorem moving_weight_one_bounds {ℓ x y l v : ℝ} {m : ℕ}
    (hx : max ℓ (1 / 2) < x) (hm : (m : ℝ) ≤ ℓ)
    (hy : |y| + (l + 1) / 2 ≤ ℓ) (hv : 0 ≤ v) :
    (m : ℝ) < x + v ∧ (l + 1) / 2 < x + v - y ∧
      (l + 1) / 2 < x + v + y ∧ 1 / 2 < x + v := by
  have hxℓ := lt_of_le_of_lt (le_max_left _ _) hx
  have hxh := lt_of_le_of_lt (le_max_right _ _) hx
  have h := quaternionic_exchange_bounds hy (show ℓ + 0 < x by linarith) hv
  exact ⟨by linarith, by linarith [lt_of_lt_of_le h (min_le_left _ _)],
    by linarith [lt_of_lt_of_le h (min_le_right _ _)], by linarith⟩

theorem moving_sums {ℓ x y v : ℝ} (hℓ : 0 ≤ ℓ) (hv : 0 ≤ v) :
    (ℓ + 3 / 2 < x → ℓ + 3 / 2 < y → 2 < (x + v) + (y + v)) ∧
      (max ℓ (1 / 2) < x → max ℓ (1 / 2) < y → 1 < (x + v) + (y + v)) := by
  constructor
  · intros; linarith
  · intro hx hy
    linarith [lt_of_le_of_lt (le_max_right _ _) hx, lt_of_le_of_lt (le_max_right _ _) hy]

/-- The end scalar is negative, analytic and nonzero beyond its wall. -/
theorem end_scalar {κ x : ℝ} (hκ : 0 ≤ κ) (hx : κ < x) :
    (κ - x) / (κ + x) < 0 ∧
      AnalyticAt ℂ (fun z : ℂ ↦ ((κ : ℂ) - z) / (κ + z)) (x : ℂ) ∧
      ((κ : ℂ) - x) / (κ + x) ≠ 0 := by
  have hd : (κ : ℂ) + x ≠ 0 := by exact_mod_cast (show κ + x ≠ 0 by linarith)
  have hn : (κ : ℂ) - x ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr (ne_of_lt hx))
  exact ⟨div_neg_of_neg_of_pos (by linarith) (by linarith),
    (analyticAt_const.sub analyticAt_id).div (analyticAt_const.add analyticAt_id) hd,
    div_ne_zero hn hd⟩

end ClassicalFPP.SectionFive
