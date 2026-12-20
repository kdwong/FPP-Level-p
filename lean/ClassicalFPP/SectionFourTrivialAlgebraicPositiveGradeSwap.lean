import ClassicalFPP.SplitCompactCentralizer

noncomputable section
open Matrix Langlands.RealCoveringGroups
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Ax" => I ⊕ I
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

private def oppositeAxis : Ax → Ax
  | .inl i => .inr i
  | .inr i => .inl i

local notation "opp" => oppositeAxis

omit [Fintype I] [DecidableEq I] in
private theorem oppositeAxis_involutive : Function.Involutive (opp : Ax → Ax) := by
  intro i
  cases i <;> rfl

omit [Fintype I] [DecidableEq I] in
private theorem oppositeAxis_weight (c : I → ℝ) (i : Ax) : w c (opp i) = -w c i := by
  cases i <;> simp [oppositeAxis, OrdinaryInduction.splitDiagonalWeights]

private def mergeTwoLineGrades (a b x : ℝ) : ℝ :=
  if a ≤ x ∧ x ≤ b then a else if a ≤ -x ∧ -x ≤ b then -a else x

private theorem mergeTwoLineGrades_odd (a b : ℝ) (ha : 0 < a) (x : ℝ) :
    mergeTwoLineGrades a b (-x) = -mergeTwoLineGrades a b x := by
  unfold mergeTwoLineGrades
  rw [neg_neg]
  split_ifs <;> grind

private theorem mergeTwoLineGrades_monotone (a b : ℝ) (ha : 0 < a) :
    Monotone (mergeTwoLineGrades a b) := by
  intro x y hxy
  unfold mergeTwoLineGrades
  split_ifs <;> grind

private theorem mergeTwoLineGrades_lost (a b : ℝ) (ha : 0 < a) {x y : ℝ} (h : x < y)
    (hc : ¬mergeTwoLineGrades a b x < mergeTwoLineGrades a b y) :
    (a ≤ x ∧ x ≤ b) ∧ (a ≤ y ∧ y ≤ b) ∨
      (a ≤ -x ∧ -x ≤ b) ∧ (a ≤ -y ∧ -y ≤ b) := by
  unfold mergeTwoLineGrades at hc
  split_ifs at hc <;> grind

/-- Exchanging adjacent positive grades and their negatives preserves
the graded eigenspaces. The strict reversals involve exactly the two
positive grades and their negative counterparts. The grades may have
arbitrary multiplicities. -/
theorem exists_algebraic_adjacentPositiveGradeSwap (c : I → ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hgap : ∀ i : Ax, a ≤ w c i → w c i ≤ b → w c i = a ∨ w c i = b) :
    ∃ y d : I → ℝ,
      (∀ i : Ax, w c i = a ∨ w c i = b → w d i = a) ∧
      (∀ i j : Ax, w d i < w d j → w c i < w c j ∧ w y i < w y j) ∧
      (∀ i j : Ax, w y i = w y j ↔ w c i = w c j) ∧
      (∀ i j : Ax, (w c i < w c j ∧ w y j < w y i) ↔
        (w c i = a ∧ w c j = b) ∨ (w c i = -b ∧ w c j = -a)) ∧
      ∀ i j : Ax, (w c i < w c j ∧ w d i = w d j) ↔
        (w c i = a ∧ w c j = b) ∨ (w c i = -b ∧ w c j = -a) := by
  let f := mergeTwoLineGrades a b
  let s := Equiv.swap a b
  let E (t : ℝ) := if t < 0 then -s (-t) else s t
  have hb := ha.trans hab
  have hs0 : s 0 = 0 := Equiv.swap_apply_of_ne_of_ne ha.ne hb.ne
  have hpos {t : ℝ} (ht : 0 < t) : 0 < s t := by
    rw [show s t = _ from Equiv.swap_apply_def a b t]
    split_ifs <;> assumption
  have hnonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ s t := by
    rcases ht.eq_or_lt with h | h
    · rw [← h, hs0]
    · exact (hpos h).le
  have hodd (t : ℝ) : E (-t) = -E t := by
    rcases lt_trichotomy t 0 with ht | ht | ht
    · simp [E, ht, not_lt_of_ge (neg_pos.mpr ht).le]
    · simp [E, ht, hs0]
    · simp [E, neg_lt_zero.mpr ht, not_lt_of_ge ht.le]
  have hinj : Function.Injective E := by
    intro u v h
    by_cases hu : u < 0 <;> by_cases hv : v < 0 <;> simp only [E, hu, hv, if_true, if_false] at h
    · exact neg_injective (s.injective (neg_injective h))
    · linarith [hpos (neg_pos.mpr hu), hnonneg (le_of_not_gt hv)]
    · linarith [hnonneg (le_of_not_gt hu), hpos (neg_pos.mpr hv)]
    · exact s.injective h
  have hEa : E a = b := (if_neg (not_lt_of_ge ha.le)).trans (Equiv.swap_apply_left a b)
  have hEb : E b = a := (if_neg (not_lt_of_ge hb.le)).trans (Equiv.swap_apply_right a b)
  have hfa : f a = a := if_pos ⟨le_rfl, hab.le⟩
  have hfb : f b = a := if_pos ⟨hab.le, le_rfl⟩
  have hf₀ (t : ℝ) (ht : 0 ≤ t) : f (E t) = f t := by
    by_cases hta : t = a
    · rw [hta, hEa, hfb, hfa]
    by_cases htb : t = b
    · rw [htb, hEb, hfb, hfa]
    rw [show E t = t from (if_neg (not_lt_of_ge ht)).trans (Equiv.swap_apply_of_ne_of_ne hta htb)]
  have hf (t : ℝ) : f (E t) = f t := by
    by_cases ht : 0 ≤ t
    · exact hf₀ t ht
    have h := hf₀ (-t) (neg_nonneg.mpr (le_of_not_ge ht))
    rw [hodd] at h
    change mergeTwoLineGrades a b (-(E t)) = mergeTwoLineGrades a b (-t) at h
    rw [mergeTwoLineGrades_odd a b ha, mergeTwoLineGrades_odd a b ha] at h
    exact neg_injective h
  let y := E ∘ c
  let d := f ∘ c
  have hy (i : Ax) : w y i = E (w c i) := by
    cases i with
    | inl i => rfl
    | inr i => exact (hodd (c i)).symm
  have hd (i : Ax) : w d i = f (w c i) := by
    cases i with
    | inl i => rfl
    | inr i => exact (mergeTwoLineGrades_odd a b ha (c i)).symm
  have hdy (i : Ax) : w d i = f (w y i) := (hd i).trans (by rw [hy, hf])
  have hmono := mergeTwoLineGrades_monotone a b ha
  have hgap' {r t : Ax} (hr : a ≤ w c r ∧ w c r ≤ b) (ht : a ≤ w c t ∧ w c t ≤ b)
      (h : w c r < w c t) : w c r = a ∧ w c t = b := by
    rcases hgap r hr.1 hr.2 with h₁ | h₁ <;>
      rcases hgap t ht.1 ht.2 with h₂ | h₂ <;>
      constructor <;> linarith
  refine ⟨y, d, ?_, ?_, fun i j ↦ by rw [hy, hy, hinj.eq_iff], ?_, ?_⟩
  · rintro i (h | h)
    · rw [hd, h, hfa]
    · rw [hd, h, hfb]
  · intro i j h
    exact ⟨lt_of_not_ge (fun h' ↦ (not_lt_of_ge (hmono h')) (by simpa only [hd] using h)),
      lt_of_not_ge (fun h' ↦ (not_lt_of_ge (hmono h')) (by simpa only [hdy] using h))⟩
  · intro i j
    constructor
    · rintro ⟨h, h'⟩
      have hl : ¬ f (w c i) < f (w c j) := by
        rw [← hd, ← hd, hdy, hdy]
        exact not_lt_of_ge (hmono h'.le)
      rcases mergeTwoLineGrades_lost a b ha h hl with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact Or.inl (hgap' hi hj h)
      · have hneg : w c (opp j) < w c (opp i) := by
          simpa only [oppositeAxis_weight] using neg_lt_neg h
        have he := hgap' (r := opp j) (t := opp i)
          (by simpa only [oppositeAxis_weight] using hj)
          (by simpa only [oppositeAxis_weight] using hi) hneg
        rw [oppositeAxis_weight, oppositeAxis_weight] at he
        exact Or.inr ⟨by linarith [he.2], by linarith [he.1]⟩
    · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
      · rw [hy, hy, hi, hj, hEa, hEb]
        exact ⟨hab, hab⟩
      · rw [hy, hy, hi, hj, hodd, hodd, hEa, hEb]
        exact ⟨neg_lt_neg hab, neg_lt_neg hab⟩

  · intro i j
    constructor
    · rintro ⟨h, h'⟩
      have hl : ¬ f (w c i) < f (w c j) := by rw [← hd, ← hd, h']; exact lt_irrefl _
      rcases mergeTwoLineGrades_lost a b ha h hl with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact Or.inl (hgap' hi hj h)
      · have hneg : w c (opp j) < w c (opp i) := by
          simpa only [oppositeAxis_weight] using neg_lt_neg h
        have he := hgap' (r := opp j) (t := opp i)
          (by simpa only [oppositeAxis_weight] using hj)
          (by simpa only [oppositeAxis_weight] using hi) hneg
        rw [oppositeAxis_weight, oppositeAxis_weight] at he
        exact Or.inr ⟨by linarith [he.2], by linarith [he.1]⟩
    · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
      · rw [hd, hd, hi, hj, hfa, hfb]
        exact ⟨hab, rfl⟩
      · have hfa' : f (-a) = -f a := mergeTwoLineGrades_odd a b ha a
        have hfb' : f (-b) = -f b := mergeTwoLineGrades_odd a b ha b
        rw [hd, hd, hi, hj, hfa', hfb', hfa, hfb]
        exact ⟨neg_lt_neg hab, rfl⟩

end ClassicalFPP.SectionFour