import ClassicalFPP.SectionFourContentTransformGrading
import Mathlib.Data.Finset.Max

/-! The finite chain partition of positive contents and its odd monotone grading. -/

noncomputable section
open scoped Classical
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFour

/-- A chain begins at a value whose distance from every preceding value
is greater than one. -/
def contentChainStarts (A : Finset ℝ) : Finset ℝ :=
  A.filter (fun a ↦ ∀ b ∈ A, b < a → 1 < a - b)

/-- The number of chain beginnings not exceeding the given real number. -/
def contentChainRank (A : Finset ℝ) (x : ℝ) : ℕ :=
  ((contentChainStarts A).filter (· ≤ x)).card

/-- The odd extension of the positive chain ranks. -/
def contentChainStep (A : Finset ℝ) (x : ℝ) : ℝ :=
  (contentChainRank A x : ℝ) - contentChainRank A (-x)

theorem contentChainRank_monotone (A : Finset ℝ) : Monotone (contentChainRank A) := by
  intro x y hxy
  exact Finset.card_le_card (by
    intro a ha
    obtain ⟨ha, hax⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha, hax.trans hxy⟩)

theorem contentChainStep_monotone (A : Finset ℝ) : Monotone (contentChainStep A) := by
  intro x y hxy
  exact sub_le_sub (by exact_mod_cast contentChainRank_monotone A hxy)
    (by exact_mod_cast contentChainRank_monotone A (neg_le_neg hxy))

theorem contentChainStep_odd (A : Finset ℝ) (x : ℝ) :
    contentChainStep A (-x) = -contentChainStep A x := by
  simp only [contentChainStep, neg_neg]
  ring

theorem contentChainStep_zero (A : Finset ℝ) : contentChainStep A 0 = 0 := by
  simp [contentChainStep]

theorem contentChainRank_eq_zero_of_nonpos (A : Finset ℝ)
    (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : x ≤ 0) : contentChainRank A x = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro a ha hax
  have hp := hA a (Finset.mem_filter.mp ha).1
  linarith

theorem contentChainStep_of_nonneg (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : 0 ≤ x) :
    contentChainStep A x = (contentChainRank A x : ℝ) := by
  rw [contentChainStep, contentChainRank_eq_zero_of_nonpos A hA (neg_nonpos.mpr hx)]
  simp

theorem contentChainStep_pos_of_mem (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : x ∈ A) : 0 < contentChainStep A x := by
  rw [contentChainStep_of_nonneg A hA (hA x hx).le]
  apply Nat.cast_pos.mpr
  apply Finset.card_pos.mpr
  let a := A.min' ⟨x, hx⟩
  have ha : a ∈ A := Finset.min'_mem A ⟨x, hx⟩
  refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha, ?_⟩, ?_⟩⟩
  · intro b hb hba
    exact False.elim ((not_lt_of_ge (Finset.min'_le A b hb)) hba)
  · exact Finset.min'_le A x hx

/-- Values at distance at most one belong to the same chain. -/
theorem contentChainRank_eq_of_close (A : Finset ℝ) {x y : ℝ}
    (hx : x ∈ A) (hxy : x ≤ y) (hgap : y - x ≤ 1) :
    contentChainRank A x = contentChainRank A y := by
  apply congrArg Finset.card
  ext a
  constructor
  · intro ha
    obtain ⟨ha, hax⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha, hax.trans hxy⟩
  · intro ha
    obtain ⟨ha, hay⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    by_contra h
    have hs := (Finset.mem_filter.mp ha).2 x hx (lt_of_not_ge h)
    linarith

theorem contentChainStep_eq_of_close (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a)
    {x y : ℝ} (hx : x ∈ A) (hxy : x ≤ y) (hgap : y - x ≤ 1) :
    contentChainStep A x = contentChainStep A y := by
  rw [contentChainStep_of_nonneg A hA (hA x hx).le,
    contentChainStep_of_nonneg A hA ((hA x hx).le.trans hxy),
    contentChainRank_eq_of_close A hx hxy hgap]

theorem contentChainRank_lt_of_start (A : Finset ℝ) {x y : ℝ}
    (hxy : x < y) (hy : y ∈ contentChainStarts A) :
    contentChainRank A x < contentChainRank A y := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨ha, hax⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha, hax.trans hxy.le⟩
  · intro heq
    have hm : y ∈ (contentChainStarts A).filter (· ≤ y) := Finset.mem_filter.mpr ⟨hy, le_rfl⟩
    rw [← heq] at hm
    exact hxy.not_ge (Finset.mem_filter.mp hm).2

/-- A gap greater than one between consecutive values starts a new chain. -/
theorem contentChainStep_lt_of_gap (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a)
    {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) (hgap : 1 < y - x)
    (hconsecutive : ∀ z ∈ A, x < z → z < y → False) :
    contentChainStep A x < contentChainStep A y := by
  rw [contentChainStep_of_nonneg A hA (hA x hx).le,
    contentChainStep_of_nonneg A hA (hA y hy).le]
  apply Nat.cast_lt.mpr
  apply contentChainRank_lt_of_start A hxy
  refine Finset.mem_filter.mpr ⟨hy, ?_⟩
  intro b hb hby
  have hbx : b ≤ x := le_of_not_gt (fun hxb ↦ hconsecutive b hb hxb hby)
  linarith

/-- Every fibre of the chain grading is order-convex. -/
theorem contentChainStep_eq_of_between (A : Finset ℝ) {x y z : ℝ}
    (hxy : x ≤ y) (hyz : y ≤ z) (heq : contentChainStep A x = contentChainStep A z) :
    contentChainStep A y = contentChainStep A x := by
  exact le_antisymm ((contentChainStep_monotone A hyz).trans_eq heq.symm)
    (contentChainStep_monotone A hxy)

/-- Consecutive members of a fibre have distance at most one. -/
theorem contentChainStep_fibre_gap (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a)
    {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y)
    (heq : contentChainStep A x = contentChainStep A y)
    (hconsecutive : ∀ z ∈ A, contentChainStep A z = contentChainStep A x →
      x < z → z < y → False) : y - x ≤ 1 := by
  by_contra hgap
  have hlt := contentChainStep_lt_of_gap A hA hx hy hxy (lt_of_not_ge hgap)
    (fun z hz hxz hzy ↦ hconsecutive z hz
      (contentChainStep_eq_of_between A hxz.le hzy.le heq) hxz hzy)
  exact hlt.ne heq

/-- The finite set of positive absolute values of a grading. -/
def positiveContentValues {I : Type*} [Fintype I] (c : I → ℝ) : Finset ℝ :=
  (Finset.univ.image (fun i ↦ |c i|)).filter (0 < ·)

/-- The chain grading of a finite real-valued grading. -/
def contentChainGrading {I : Type*} [Fintype I] (c : I → ℝ) : ℝ → ℝ :=
  contentChainStep (positiveContentValues c)

theorem contentChainGrading_monotone {I : Type*} [Fintype I] (c : I → ℝ) :
    Monotone (contentChainGrading c) := contentChainStep_monotone _

theorem contentChainGrading_odd {I : Type*} [Fintype I] (c : I → ℝ) (x : ℝ) :
    contentChainGrading c (-x) = -contentChainGrading c x := contentChainStep_odd _ x

theorem contentChainGrading_zero {I : Type*} [Fintype I] (c : I → ℝ) :
    contentChainGrading c 0 = 0 := contentChainStep_zero _

theorem contentChainGrading_abs_pos {I : Type*} [Fintype I] (c : I → ℝ) (i : I)
    (hi : c i ≠ 0) : 0 < contentChainGrading c |c i| := by
  apply contentChainStep_pos_of_mem
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      abs_pos.mpr hi⟩

theorem contentChainGrading_ne_zero_iff {I : Type*} [Fintype I] (c : I → ℝ) (i : I) :
    contentChainGrading c (c i) ≠ 0 ↔ c i ≠ 0 := by
  constructor
  · intro h hi
    exact h (by rw [hi, contentChainGrading_zero])
  · intro hi
    have hp := contentChainGrading_abs_pos c i hi
    rcases lt_or_gt_of_ne hi with hn | hn
    · rw [abs_of_neg hn, contentChainGrading_odd] at hp
      linarith
    · rw [abs_of_pos hn] at hp
      exact hp.ne'

/-- A positive grade has positive original content. -/
theorem contentChainGrading_pos_iff {I : Type*} [Fintype I] (c : I → ℝ) (i : I) :
    0 < contentChainGrading c (c i) ↔ 0 < c i := by
  constructor
  · intro hp
    by_contra hn
    have hle := contentChainGrading_monotone c (le_of_not_gt hn)
    rw [contentChainGrading_zero] at hle
    linarith
  · intro hp
    have h := contentChainGrading_abs_pos c i hp.ne'
    rwa [abs_of_pos hp] at h

/-- A negative grade has negative original content. -/
theorem contentChainGrading_neg_of_neg {I : Type*} [Fintype I] (c : I → ℝ) (i : I)
    (hi : contentChainGrading c (c i) < 0) : c i < 0 :=
  lt_of_not_ge fun hn ↦ (not_le_of_gt hi) (by
    simpa only [contentChainGrading_zero] using contentChainGrading_monotone c hn)

/-- Crossing into a different positive chain requires a gap greater than one. -/
theorem contentChainGrading_positive_boundary {I : Type*} [Fintype I]
    (c : I → ℝ) (i j : I) (hij : c j ≤ c i)
    (hj : 0 < contentChainGrading c (c j))
    (hne : contentChainGrading c (c i) ≠ contentChainGrading c (c j)) :
    1 < c i - c j := by
  have hp := (contentChainGrading_pos_iff c j).mp hj
  by_contra hn
  apply hne
  symm
  apply contentChainStep_eq_of_close
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨j, Finset.mem_univ _, abs_of_pos hp⟩, hp⟩
  · exact hij
  · exact le_of_not_gt hn

/-- The corresponding outward boundary of a negative chain has the same gap. -/
theorem contentChainGrading_negative_boundary {I : Type*} [Fintype I]
    (c : I → ℝ) (i j : I) (hij : c j ≤ c i)
    (hi : contentChainGrading c (c i) < 0)
    (hne : contentChainGrading c (c j) ≠ contentChainGrading c (c i)) :
    1 < c i - c j := by
  have hneg := contentChainGrading_neg_of_neg c i hi
  have heq : ¬ contentChainGrading c (-c i) = contentChainGrading c (-c j) := by
    rw [contentChainGrading_odd, contentChainGrading_odd]
    intro h
    exact hne (neg_injective h).symm
  by_contra hn
  apply heq
  apply contentChainStep_eq_of_close
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, abs_of_neg hneg⟩, neg_pos.mpr hneg⟩
  · linarith
  · linarith

end ClassicalFPP.SectionFour
