import ClassicalFPP.SectionFourRawParallelogramSignature

/-! Raising two coordinates with free original row boundaries. -/

noncomputable section
open scoped Classical
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFour

/-- Raising two distinct integral coordinates preserves dominance if
each changed coordinate is strictly below every preceding coordinate. -/
theorem raisedPair_antitone_of_strict {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i j : Fin n) (hij : i ≠ j)
    (hi : ∀ x, x < i → μ i < μ x) (hj : ∀ x, x < j → μ j < μ x) :
    Antitone (raisedPair μ i j) := by
  intro a b hab
  by_cases he : a = b
  · subst b; exact le_rfl
  have hab' : a < b := lt_of_le_of_ne hab he
  have hm := hμ hab
  have hi' : b = i → μ b < μ a := by intro h; subst b; exact hi a hab'
  have hj' : b = j → μ b < μ a := by intro h; subst b; exact hj a hab'
  simp only [raisedPair]
  split_ifs <;> subst_vars <;> omega

end ClassicalFPP.SectionFour
