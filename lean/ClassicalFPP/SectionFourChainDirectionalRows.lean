import ClassicalFPP.SectionFourChainOuterRows
import ClassicalFPP.SectionFourCoarseDirectionalRows

/-! The actual unitary directional type on a separated chain has ambient outer rows. -/

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

private theorem level_indices_distinct {n : ℕ} (s : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
    (i : Fin (contentLevelIndexSet s a).card) (j : Fin (contentLevelIndexSet s (-a)).card) :
    contentLevelIndex s a i ≠ contentNegativeLevelIndex s a j := by
  intro he
  have hi := contentLevelIndex_level s a i
  rw [he, contentNegativeLevelIndex_level s a j] at hi
  linarith

/-- A raised unitary neighbour transfers across a separated chain when
the chosen original negative coordinate can be raised strictly. -/
theorem unitary_plus_outer_rows_of_chain_entry {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (s : Fin (n + 1) → ℝ) (a : ℝ) (ha : 0 < a)
    (i : Fin (contentLevelIndexSet s a).card) (j : Fin (contentLevelIndexSet s (-a)).card)
    (hfree : ∀ x, x < contentNegativeLevelIndex s a j →
      μ (contentNegativeLevelIndex s a j) < μ x)
    (hsep : ∀ k : Fin n, s k.castSucc ≠ a → s k.succ = a →
      1 < signedContent μ k.castSucc - signedContent μ k.succ)
    (hlocal : ((contentLocalTwistedWeight s a μ).shift .plus i j).IsDominantIntegral) :
    IsFoldedRowDominant μ (unfoldedDirectionalWeight μ .plus
      (contentLevelIndex s a i) (contentNegativeLevelIndex s a j)) := by
  have hdom : (contentLocalTwistedWeight s a (unfoldedDirectionalWeight μ .plus
      (contentLevelIndex s a i) (contentNegativeLevelIndex s a j))).IsDominantIntegral := by
    rw [contentLocalTwistedWeight_directional s a ha]
    exact hlocal
  have hlevels := contentLocal_weight_antitone_on_levels s a ha _ hdom
  have hd := raisedPair_dominant_of_chain_entry μ hμ s a
    (contentLevelIndex s a i) (contentNegativeLevelIndex s a j)
    (level_indices_distinct s a ha i j) (contentLevelIndex_level s a i) hlevels.1 hfree hsep
  exact ⟨hd.antitoneOn _, hd.antitoneOn _⟩

/-- The lowered direction has the dual conclusion when the original
positive coordinate can be lowered strictly. -/
theorem unitary_minus_outer_rows_of_chain_exit {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (s : Fin (n + 1) → ℝ) (a : ℝ) (ha : 0 < a)
    (i : Fin (contentLevelIndexSet s a).card) (j : Fin (contentLevelIndexSet s (-a)).card)
    (hfree : ∀ x, contentLevelIndex s a i < x → μ x < μ (contentLevelIndex s a i))
    (hsep : ∀ k : Fin n, s k.castSucc = -a → s k.succ ≠ -a →
      1 < signedContent μ k.castSucc - signedContent μ k.succ)
    (hlocal : ((contentLocalTwistedWeight s a μ).shift .minus i j).IsDominantIntegral) :
    IsFoldedRowDominant μ (unfoldedDirectionalWeight μ .minus
      (contentLevelIndex s a i) (contentNegativeLevelIndex s a j)) := by
  have hdom : (contentLocalTwistedWeight s a (unfoldedDirectionalWeight μ .minus
      (contentLevelIndex s a i) (contentNegativeLevelIndex s a j))).IsDominantIntegral := by
    rw [contentLocalTwistedWeight_directional s a ha]
    exact hlocal
  have hlevels := contentLocal_weight_antitone_on_levels s a ha _ hdom
  have hd := loweredPair_dominant_of_chain_exit μ hμ s a
    (contentLevelIndex s a i) (contentNegativeLevelIndex s a j)
    (level_indices_distinct s a ha i j) (contentNegativeLevelIndex_level s a j) hlevels.2 hfree hsep
  exact ⟨hd.antitoneOn _, hd.antitoneOn _⟩

end ClassicalFPP.SectionFour
