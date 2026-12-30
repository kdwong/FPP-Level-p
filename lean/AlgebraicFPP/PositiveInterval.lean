import AlgebraicFPP.IntervalTranslation
import ClassicalFPP.SectionSixContentBoundaries

/-! A positive block of the two rows and its coarser grading. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 320000

namespace ClassicalFPP.SectionSix

variable {a b p q ε δ : ℕ} {α : Weight a} {β : Weight b}
  {r : Fin p ↪o Fin a} {r' : Fin q ↪o Fin b} {t : ℝ}

/-- The two rows of the Levi block occupy exactly a common
closed interval of positive contents. -/
structure PositiveInterval (α : Weight a) (β : Weight b) (ε δ : ℕ) (t : ℝ)
    (r : Fin p ↪o Fin a) (r' : Fin q ↪o Fin b) where
  lower : ℝ
  upper : ℝ
  positive : 0 < lower
  le : lower ≤ upper
  top : ∀ i, lower ≤ rowContent α β ε δ t i ∧
    rowContent α β ε δ t i ≤ upper ↔ i ∈ Set.range r
  bottom : ∀ j, lower ≤ rowContent β α δ ε t j ∧
    rowContent β α δ ε t j ≤ upper ↔ j ∈ Set.range r'

namespace PositiveInterval

variable (B : PositiveInterval α β ε δ t r r')

def x := intervalGrade B.lower B.upper ∘ rowContent α β ε δ t
def y := intervalGrade B.lower B.upper ∘ rowContent β α δ ε t

def character (u : ℝ) := intervalTranslation B.x B.y ε δ p q u t

theorem x_nonneg (i : Fin a) : 0 ≤ B.x i := by
  rw [x,Function.comp_apply,intervalGrade_nonneg B.positive B.le (show 0 ≤ rowContent α β ε δ t i from content_nonneg _ _ _)]
  split_ifs <;> norm_num

theorem y_nonneg (j : Fin b) : 0 ≤ B.y j := by
  rw [y,Function.comp_apply,intervalGrade_nonneg B.positive B.le (show 0 ≤ rowContent β α δ ε t j from content_nonneg _ _ _)]
  split_ifs <;> norm_num

theorem first (hα : Antitone α) (hβ : Antitone β) : IntervalRow B.x r :=
  IntervalRow.of_contents B.positive B.le _ (rowContent_antitone hα hβ ε δ t)
    (fun _ ↦ content_nonneg _ _ _) B.top

theorem second (hα : Antitone α) (hβ : Antitone β) : IntervalRow B.y r' :=
  IntervalRow.of_contents B.positive B.le _ (rowContent_antitone hβ hα δ ε t)
    (fun _ ↦ content_nonneg _ _ _) B.bottom

end PositiveInterval
end ClassicalFPP.SectionSix
