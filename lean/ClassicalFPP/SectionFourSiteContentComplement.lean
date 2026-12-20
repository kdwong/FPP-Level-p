import ClassicalFPP.SectionFourSiteContentRestriction
import ClassicalFPP.SectionFourContentLevelDelta

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFour

/-- A complementary multiset contributes precisely its sites below
the retained site; sites above the retained site contribute nothing. -/
theorem unitarySiteContent_complement
    (all inside outside : Multiset ℝ) (offset x : ℝ)
    (hall : all = inside.map (fun y ↦ y + offset) + outside)
    (hne : x + offset ∉ outside) :
    unitarySiteContent all (x + offset) = unitarySiteContent inside x + offset -
      ((outside.filter (· < x + offset)).card : ℝ) := by
  have hf : ((inside.map (fun y ↦ y + offset)).filter (· < x + offset)).card =
      (inside.filter (· < x)).card := by
    simp only [Multiset.filter_map, Function.comp_def, add_lt_add_iff_right, Multiset.card_map]
  have hc : (inside.map (fun y ↦ y + offset)).count (x + offset) = inside.count x :=
    Multiset.count_map_eq_count' _ _ (fun _ _ h ↦ add_right_cancel h) x
  unfold unitarySiteContent
  rw [hall, Multiset.filter_add, Multiset.card_add, hf, Multiset.count_add, hc,
    Multiset.count_eq_zero.mpr hne, add_zero]
  push_cast
  ring

/-- The two strict exterior signed regions are disjoint. -/
theorem contentLevel_exterior_card {n : ℕ} (s : Fin n → ℝ) (a : ℝ) (ha : 0 < a) :
    ((Finset.univ.val.map s).filter (a < |·|)).card =
      contentAboveCount s a + contentBelowCount s (-a) := by
  have heq : (Finset.univ.val.map s).filter (a < |·|) =
      (Finset.univ.val.map s).filter (a < ·) +
        (Finset.univ.val.map s).filter (· < -a) := by
    rw [Multiset.filter_add_filter]
    have hi : ((Finset.univ.val.map s).filter (fun x ↦ a < x ∧ x < -a)) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro x _ hx
      linarith [hx.1, hx.2]
    rw [hi, add_zero]
    apply Multiset.filter_congr
    intro x _
    rw [lt_abs]
    constructor <;> intro h <;> rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rw [heq, Multiset.card_add]
  simp only [Multiset.filter_map, Function.comp_def, Multiset.card_map]
  rfl

/-- Odd monotone functions preserve absolute values. -/
theorem oddMonotone_abs (F : ℝ → ℝ) (hmono : Monotone F)
    (hodd : ∀ x, F (-x) = -F x) (x : ℝ) : |F x| = F |x| := by
  have hzero : F 0 = 0 := by have h := hodd 0; rw [neg_zero] at h; linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by simpa only [hzero] using hmono hx)]
  · rw [abs_of_nonpos hx, hodd, abs_of_nonpos (by simpa only [hzero] using hmono hx)]

end ClassicalFPP.SectionFour
