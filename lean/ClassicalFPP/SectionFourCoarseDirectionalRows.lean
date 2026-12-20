import ClassicalFPP.SectionFourCoarseOuterRows
import ClassicalFPP.SectionFourOriginalLocalWeightCoordinates

noncomputable section
open scoped Classical

set_option quotPrecheck false
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- A dominant raised unitary type gives the ambient outer inequalities
under the negative-content margin. The grading may be retained from an
earlier prescribed row with the same coarse signs. -/
theorem coarse_plus_outer_rows_of_margin {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (s : Fin (n + 1) → ℝ)
    (hsign : signContentGrading (signedContent μ) = s)
    (i : Fin (contentLevelIndexSet s 1).card) (j : Fin (contentLevelIndexSet s (-1)).card)
    (hp : 0 < signedContent μ (contentLevelIndex s 1 i))
    (hn : signedContent μ (contentNegativeLevelIndex s 1 j) < -1)
    (hlocal : ((contentLocalTwistedWeight s 1 μ).shift .plus i j).IsDominantIntegral) :
    IsFoldedRowDominant μ
      (unfoldedDirectionalWeight μ .plus (contentLevelIndex s 1 i) (contentNegativeLevelIndex s 1 j)) := by
  subst s
  apply raisedPair_outer_rows_of_coarse_weight μ hμ _ _ hp hn
  exact Eq.mpr (congrArg (fun weight ↦ weight.IsDominantIntegral)
    (contentLocalTwistedWeight_directional _ 1 zero_lt_one μ .plus i j)) hlocal

/-- A dominant lowered unitary type gives the ambient outer inequalities
under the positive-content margin, with the same retained coarse grading. -/
theorem coarse_minus_outer_rows_of_margin {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (s : Fin (n + 1) → ℝ)
    (hsign : signContentGrading (signedContent μ) = s)
    (i : Fin (contentLevelIndexSet s 1).card) (j : Fin (contentLevelIndexSet s (-1)).card)
    (hp : 1 < signedContent μ (contentLevelIndex s 1 i))
    (hn : signedContent μ (contentNegativeLevelIndex s 1 j) < 0)
    (hlocal : ((contentLocalTwistedWeight s 1 μ).shift .minus i j).IsDominantIntegral) :
    IsFoldedRowDominant μ
      (unfoldedDirectionalWeight μ .minus (contentLevelIndex s 1 i) (contentNegativeLevelIndex s 1 j)) := by
  subst s
  apply loweredPair_outer_rows_of_coarse_weight μ hμ _ _ hp hn
  exact Eq.mpr (congrArg (fun weight ↦ weight.IsDominantIntegral)
    (contentLocalTwistedWeight_directional _ 1 zero_lt_one μ .minus i j)) hlocal

end ClassicalFPP.SectionFour
