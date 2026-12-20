import ClassicalFPP.SectionFourChainDirectionalRows
import ClassicalFPP.SectionFourContentChainGrading

/-! The actual content-chain grading discharges the other-chain boundary inequalities. -/

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
local notation "c" => signedContent μ
local notation "s" => contentChainGrading c ∘ c

include hμ

/-- No separation premise remains for the actual chain grading: a free
negative coordinate and dominant raised local type give ambient outer rows. -/
theorem unitary_plus_outer_rows_of_content_chain
    (a : ℝ) (ha : 0 < a)
    (i : Fin (contentLevelIndexSet s a).card) (j : Fin (contentLevelIndexSet s (-a)).card)
    (hfree : ∀ x, x < contentNegativeLevelIndex s a j →
      μ (contentNegativeLevelIndex s a j) < μ x)
    (hlocal : ((contentLocalTwistedWeight s a μ).shift .plus i j).IsDominantIntegral) :
    IsFoldedRowDominant μ (unfoldedDirectionalWeight μ .plus
      (contentLevelIndex s a i) (contentNegativeLevelIndex s a j)) := by
  apply unitary_plus_outer_rows_of_chain_entry μ hμ s a ha i j hfree _ hlocal
  intro k hprev hnext
  apply contentChainGrading_positive_boundary c k.castSucc k.succ
    (signedContent_antitone μ hμ (Fin.castSucc_le_succ k))
    (show 0 < contentChainGrading c (c k.succ) by change 0 < s k.succ; rw [hnext]; exact ha)
  intro he
  exact hprev (he.trans hnext)

/-- The dual statement for a free positive coordinate and the lowered type. -/
theorem unitary_minus_outer_rows_of_content_chain
    (a : ℝ) (ha : 0 < a)
    (i : Fin (contentLevelIndexSet s a).card) (j : Fin (contentLevelIndexSet s (-a)).card)
    (hfree : ∀ x, contentLevelIndex s a i < x → μ x < μ (contentLevelIndex s a i))
    (hlocal : ((contentLocalTwistedWeight s a μ).shift .minus i j).IsDominantIntegral) :
    IsFoldedRowDominant μ (unfoldedDirectionalWeight μ .minus
      (contentLevelIndex s a i) (contentNegativeLevelIndex s a j)) := by
  apply unitary_minus_outer_rows_of_chain_exit μ hμ s a ha i j hfree _ hlocal
  intro k hprev hnext
  apply contentChainGrading_negative_boundary c k.castSucc k.succ
    (signedContent_antitone μ hμ (Fin.castSucc_le_succ k))
    (show contentChainGrading c (c k.castSucc) < 0 by rw [show contentChainGrading c (c k.castSucc) = -a from hprev]; linarith)
  intro he
  exact hnext (he.trans hprev)

end ClassicalFPP.SectionFour
