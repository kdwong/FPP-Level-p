import ClassicalFPP.SectionFourContentTransformGrading

/-! Refine the two levels of absolute value $a$ in an odd monotone
grading. The other level sets remain intact. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace ClassicalFPP.SectionFour.LevelRefinement

variable {a x y : ℝ} {F : ℝ → ℝ}

/-- A strictly increasing coordinate on the nonnegative half-line
with values in the half-open unit interval. -/
private def part (x : ℝ) := 1 - (1 + max x 0)⁻¹

private theorem part_nonneg (x : ℝ) : 0 ≤ part x :=
  sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (le_max_right _ _)))

private theorem part_lt (x : ℝ) : part x < 1 :=
  sub_lt_self _ (inv_pos.mpr (by positivity))

private theorem part_mono : Monotone part := by
  intro x y h
  have he : max x 0 ≤ max y 0 := max_le_max h le_rfl
  have hx := le_max_right x 0
  have hy := le_max_right y 0
  unfold part
  exact sub_le_sub_left ((inv_le_inv₀ (by linarith) (by linarith)).mpr (by linarith)) _

private theorem part_strict (hx : 0 ≤ x) (h : x < y) : part x < part y := by
  unfold part
  rw [max_eq_left hx,max_eq_left (hx.trans h.le)]
  exact sub_lt_sub_left (inv_lt_inv₀ (by linarith) (by linarith) |>.mpr (by linarith)) _

private def bump (F : ℝ → ℝ) (a x : ℝ) : ℝ :=
  if F x < a then 0 else if F x = a then part x else 1

private theorem bump_mono (h : Monotone F) (a : ℝ) : Monotone (bump F a) := by
  intro x y hxy
  have h₁ := h hxy
  have h₂ := part_mono hxy
  have h₃ := part_nonneg y
  have h₄ := part_lt x
  unfold bump
  split_ifs <;> try linarith
  rename_i hx hne _ he
  exact (hne (le_antisymm (h₁.trans he.le) (le_of_not_gt hx))).elim

def refineLevel (F : ℝ → ℝ) (a x : ℝ) := F x + (bump F a x - bump F a (-x))

theorem monotone (hm : Monotone F) (a : ℝ) : Monotone (refineLevel F a) :=
  fun _ _ h ↦ add_le_add (hm h)
    (sub_le_sub (bump_mono hm a h) (bump_mono hm a (neg_le_neg h)))

theorem odd (ho : ∀ t, F (-t) = -F t) (a x : ℝ) :
    refineLevel F a (-x) = -refineLevel F a x := by
  unfold refineLevel
  rw [ho,neg_neg]
  ring

theorem same_outside (ha : 0 < a) (ho : ∀ t, F (-t) = -F t)
    (hx : |F x| ≠ a) (h : F x = F y) :
    refineLevel F a x = refineLevel F a y := by
  have h₁ : F x ≠ a := by
    intro he
    exact hx (abs_of_nonneg (by linarith : 0 ≤ F x) |>.trans he)
  have h₂ : -F x ≠ a := by
    intro he
    exact hx (abs_of_nonpos (by linarith : F x ≤ 0) |>.trans he)
  simp only [refineLevel,bump,ho,← h,if_neg h₁,if_neg h₂]

theorem strict_on_level (ha : 0 < a) (hm : Monotone F) (ho : ∀ t, F (-t) = -F t)
    (hx : F x = a) (hy : F y = a) :
    refineLevel F a x < refineLevel F a y ↔ x < y := by
  have hx₀ : 0 < x := by
    have hz : F 0 = 0 := by have h := ho 0; rw [neg_zero] at h; linarith
    by_contra! h
    have := hm h
    linarith
  constructor
  · exact fun h ↦ lt_of_not_ge (fun hyx ↦ h.not_ge (monotone hm a hyx))
  intro h
  have he : -a < a := by linarith
  simp only [refineLevel,bump,ho,hx,hy,lt_self_iff_false,if_false,if_true,he]
  simpa using part_strict hx₀.le h


private def short (a x : ℝ) : ℝ := min (max x 0) a + max (x - (a+1)) 0

def collapse (a x : ℝ) : ℝ := short a x - short a (-x)

theorem collapse_monotone (a : ℝ) : Monotone (collapse a) := by
  have h : Monotone (short a) := by
    intro x y hxy
    exact add_le_add (min_le_min (max_le_max hxy le_rfl) le_rfl)
      (max_le_max (sub_le_sub hxy le_rfl) le_rfl)
  exact fun _ _ hxy ↦ sub_le_sub (h hxy) (h (neg_le_neg hxy))

theorem collapse_odd (a x : ℝ) : collapse a (-x) = -collapse a x := by
  rw [collapse,collapse,neg_neg,neg_sub]

private theorem collapse_pos (ha : 0 < a) (hx : 0 ≤ x) :
    collapse a x = min x a + max (x - (a+1)) 0 := by
  unfold collapse short
  rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),min_eq_left ha.le,
    max_eq_right (show -x - (a+1) ≤ 0 by linarith),zero_add,sub_zero]

private theorem restore_pos (ha : 0 < a) (ho : ∀ t, F (-t) = -F t) (hx : 0 ≤ F x) :
    collapse a (refineLevel F a x) = F x := by
  have h₀ : bump F a (-x) = 0 := by unfold bump; exact if_pos (by rw [ho]; linarith)
  rw [refineLevel,h₀,sub_zero]
  rcases lt_trichotomy (F x) a with h | h | h
  · rw [show bump F a x = 0 from if_pos h,add_zero,collapse_pos ha hx,
      min_eq_left h.le,max_eq_right (by linarith : F x - (a+1) ≤ 0),add_zero]
  · have hp := part_nonneg x
    have hu := part_lt x
    rw [show bump F a x = part x by simp [bump,h],h,collapse_pos ha (by linarith),
      min_eq_right (by linarith : a ≤ a + part x),
      max_eq_right (by linarith : a + part x - (a+1) ≤ 0),add_zero]
  have he : bump F a x = 1 := by simp [bump,h.not_gt,h.ne']
  rw [he,collapse_pos ha (by linarith),min_eq_right (by linarith : a ≤ F x + 1),
    max_eq_left (by linarith : 0 ≤ F x + 1 - (a+1))]
  ring

theorem restore (ha : 0 < a) (ho : ∀ t, F (-t) = -F t) (x : ℝ) :
    collapse a (refineLevel F a x) = F x := by
  rcases le_total 0 (F x) with h | h
  · exact restore_pos ha ho h
  have hn := restore_pos (x := -x) ha ho (by rw [ho]; exact neg_nonneg.mpr h)
  rwa [odd ho,collapse_odd,ho,neg_inj] at hn

end ClassicalFPP.SectionFour.LevelRefinement
