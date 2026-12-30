import AlgebraicFPP.OrthogonalCoarsening

/-! Retain the original signed contents on one unitary interval and
leave each of the other grading spaces unsplit. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ClassicalFPP.SectionSix

private def positiveRefinement (l h x : ℝ) : ℝ :=
  if x < l then 0 else if h < x then h + 1 else x

/-- The two intervals of absolute grade one retain their contents.
All other grades are constant on each level. -/
def intervalRefinement (l h x : ℝ) : ℝ :=
  positiveRefinement l h x - positiveRefinement l h (-x)

variable {l h : ℝ}

theorem intervalRefinement_odd (l h x : ℝ) :
    intervalRefinement l h (-x) = -intervalRefinement l h x := by
  rw [intervalRefinement,intervalRefinement,neg_neg,neg_sub]

theorem intervalRefinement_monotone (hl : 0 < l) (hle : l ≤ h) :
    Monotone (intervalRefinement l h) := by
  have hm : Monotone (positiveRefinement l h) := by
    intro x y hxy
    unfold positiveRefinement
    split_ifs <;> linarith
  intro x y hxy
  exact sub_le_sub (hm hxy) (hm (neg_le_neg hxy))

theorem intervalRefinement_nonneg (hl : 0 < l) (hle : l ≤ h) {x : ℝ} (hx : 0 ≤ x) :
    intervalRefinement l h x = if x < l then 0 else if h < x then h + 1 else x := by
  unfold intervalRefinement
  have hz : positiveRefinement l h (-x) = 0 := if_pos (by linarith)
  rw [hz,sub_zero]
  rfl

theorem intervalGrade_refinement (hl : 0 < l) (hle : l ≤ h) (x : ℝ) :
    intervalGrade l h (intervalRefinement l h x) = intervalGrade l h x := by
  have aux (y : ℝ) (hy : 0 ≤ y) :
      intervalGrade l h (intervalRefinement l h y) = intervalGrade l h y := by
    have hz : 0 ≤ intervalRefinement l h y := by
      rw [intervalRefinement_nonneg hl hle hy]
      split_ifs <;> linarith
    rw [intervalGrade_nonneg hl hle hz, intervalGrade_nonneg hl hle hy,
      intervalRefinement_nonneg hl hle hy]
    by_cases h₀ : y < l
    · simp [h₀,not_le.mpr h₀,not_le.mpr hl,not_lt.mpr (hl.le.trans hle),
        not_lt.mpr (h₀.le.trans hle)]
    by_cases h₁ : h < y
    · simp [h₀,h₁,hle.trans h₁.le,show l ≤ h + 1 by linarith]
    simp only [if_neg h₀, if_neg h₁]
  rcases le_total 0 x with hx | hx
  · exact aux x hx
  have he := aux (-x) (neg_nonneg.mpr hx)
  rw [intervalRefinement_odd,intervalGrade_odd,intervalGrade_odd,neg_inj] at he
  exact he

theorem intervalRefinement_formula (hl : 0 < l) (hle : l ≤ h) (x : ℝ) :
    intervalRefinement l h x =
      if |intervalGrade l h x| = 1 then x else (h + 1) / 2 * intervalGrade l h x := by
  have aux (y : ℝ) (hy : 0 ≤ y) :
      intervalRefinement l h y =
        if |intervalGrade l h y| = 1 then y else (h + 1) / 2 * intervalGrade l h y := by
    rw [intervalGrade_nonneg hl hle hy, intervalRefinement_nonneg hl hle hy]
    by_cases h₀ : y < l
    · simp [h₀, not_le.mpr h₀, not_lt.mpr (h₀.le.trans hle)]
    by_cases h₁ : h < y
    · simp only [if_neg h₀, if_pos h₁, if_pos (hle.trans h₁.le)]
      norm_num
      <;> ring
    simp [h₀,h₁,le_of_not_gt h₀]
  rcases le_total 0 x with hx | hx
  · exact aux x hx
  have he := aux (-x) (neg_nonneg.mpr hx)
  rw [intervalRefinement_odd,intervalGrade_odd,abs_neg,mul_neg] at he
  split_ifs at he ⊢ <;> exact neg_inj.mp he

theorem intervalRefinement_eq_iff (hl : 0 < l) (hle : l ≤ h) (x y : ℝ) :
    intervalRefinement l h x = intervalRefinement l h y ↔
      intervalGrade l h x = intervalGrade l h y ∧
        (|intervalGrade l h x| = 1 → x = y) := by
  constructor
  · intro he
    have hg := congrArg (intervalGrade l h) he
    rw [intervalGrade_refinement hl hle,intervalGrade_refinement hl hle] at hg
    refine ⟨hg,fun hx ↦ ?_⟩
    rw [intervalRefinement_formula hl hle,intervalRefinement_formula hl hle,← hg,
      if_pos hx,if_pos hx] at he
    exact he
  rintro ⟨hg,he⟩
  rw [intervalRefinement_formula hl hle,intervalRefinement_formula hl hle,← hg]
  split_ifs with hx
  · exact he hx
  rfl

end ClassicalFPP.SectionSix
