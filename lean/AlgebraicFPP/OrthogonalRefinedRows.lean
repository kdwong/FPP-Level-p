import AlgebraicFPP.OrthogonalIntervalCount
import AlgebraicFPP.OrthogonalIntervalRefinement
import AlgebraicFPP.OrthogonalRefinedCount

/-! The refined plane grades and their values on the selected block. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 660000
set_option maxRecDepth 2800

namespace ClassicalFPP.SectionSix
open SymplecticSum

open SectionFour
variable {a b p q ε δ : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q} {d : UnitaryBlockDatum p q} {r : ℝ}

namespace PositiveInterval

section
variable {l : Fin p ↪o Fin a} {m : Fin q ↪o Fin b}
  (U : PositiveInterval α β ε δ t l m)

def refinedX := intervalRefinement U.lower U.upper ∘ rowContent α β ε δ t
def refinedY := intervalRefinement U.lower U.upper ∘ rowContent β α δ ε t

def refinedFull : FullIndex a b ε δ → ℝ :=
  Sum.elim (Sum.elim U.refinedX U.refinedY) (fun _ ↦ 0)

private theorem nonnegative {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ intervalRefinement U.lower U.upper v := by
  rw [intervalRefinement_nonneg U.positive U.le hv]
  have := U.positive.trans_le U.le
  split_ifs <;> linarith

theorem refinedX_nonneg (i) : 0 ≤ U.refinedX i :=
  U.nonnegative (show 0 ≤ rowContent α β ε δ t i from content_nonneg _ _ _)

theorem refinedY_nonneg (j) : 0 ≤ U.refinedY j :=
  U.nonnegative (show 0 ≤ rowContent β α δ ε t j from content_nonneg _ _ _)

theorem refinedFull_nonneg (i) : 0 ≤ U.refinedFull i := by
  rcases i with (i | j) | k
  · exact U.refinedX_nonneg i
  · exact U.refinedY_nonneg j
  exact le_rfl

theorem refinedX_grade (i) : intervalGrade U.lower U.upper (U.refinedX i) = U.x i :=
  intervalGrade_refinement U.positive U.le _

theorem refinedY_grade (j) : intervalGrade U.lower U.upper (U.refinedY j) = U.y j :=
  intervalGrade_refinement U.positive U.le _

end

variable (U : PositiveInterval α β ε δ t R.top R.bottom)
  (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z)
  (hd : d.IsValid) (hm : R.Matches d r)

include hα hβ hz hd hm

theorem refined_centres (j : Fin p ⊕ Fin q) :
    U.refinedFull (R.fullIndex j) =
      (d.block (Sum.elim d.topBlock d.bottomBlock j)).content - R.shift r := by
  let v := compactPlaneContent α β ε δ t (R.inclusion j)
  have hv : intervalGrade U.lower U.upper v = 1 := by
    have h := U.fullGrade_one (R := R) hα hβ j
    cases j <;> exact h
  have hv' : U.refinedFull (R.fullIndex j) = intervalRefinement U.lower U.upper v := by
    cases j <;> rfl
  rw [hv',intervalRefinement_formula U.positive U.le,if_pos (by rw [hv,abs_one])]
  exact hm.centres hα hβ hz hd j

theorem refined_positive (j : Fin p ⊕ Fin q) :
    let v := (d.block (Sum.elim d.topBlock d.bottomBlock j)).content - R.shift r
    0 < v ∧ intervalGrade U.lower U.upper v = 1 := by
  dsimp only
  rw [← hm.centres hα hβ hz hd j]
  cases j with
  | inl i =>
    have hv := (U.top (R.top i)).mpr ⟨i,rfl⟩
    exact ⟨U.positive.trans_le hv.1,(U.first hα hβ).grade_one i⟩
  | inr i =>
    have hv := (U.bottom (R.bottom i)).mpr ⟨i,rfl⟩
    exact ⟨U.positive.trans_le hv.1,(U.second hα hβ).grade_one i⟩

end PositiveInterval
end ClassicalFPP.SectionSix
