import ClassicalFPP.SectionFourCentralContents
import ClassicalFPP.SectionFourOriginalContentPartition

/-! The ranks of the actual content factors of the central normal form. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFour

theorem central_normal_content_counts {n s j b : ℕ} (μ : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    (Finset.univ.filter (fun i ↦ signedContent μ i = 1 / 2)).card = s ∧
      (Finset.univ.filter (fun i ↦ signedContent μ i = -1 / 2)).card = s ∧
      (Finset.univ.filter (fun i ↦ signedContent μ i = 0)).card = j + b := by
  have hpos : (Finset.univ.filter (fun i ↦ signedContent μ i = 1 / 2)) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < s) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      central_normal_signedContent μ hlen hform]
    split_ifs <;> norm_num <;> omega
  have hneg : (Finset.univ.filter (fun i ↦ signedContent μ i = -1 / 2)) =
      Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < n - s) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      central_normal_signedContent μ hlen hform]
    split_ifs <;> norm_num <;> omega
  have hzero : (Finset.univ.filter (fun i ↦ signedContent μ i = 0)) =
      (Finset.univ.filter (fun i : Fin n ↦ i.val < n - s)) \
        (Finset.univ.filter (fun i : Fin n ↦ i.val < s)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      central_normal_signedContent μ hlen hform]
    split_ifs <;> norm_num <;> omega
  have hc : (Finset.univ.filter (fun i : Fin n ↦ i.val < s)).card = s := by
    rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
  have hc' : (Finset.univ.filter (fun i : Fin n ↦ i.val < n - s)).card = n - s := by
    rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ i.val < n - s)
  rw [hc', Finset.card_univ, Fintype.card_fin] at hsum
  refine ⟨by rw [hpos, hc], by rw [hneg]; omega, ?_⟩
  rw [hzero, Finset.card_sdiff_of_subset, hc', hc]
  · omega
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hi).2
      omega⟩

/-- The actual zero-content symplectic factor has rank j+b; every
nonzero content factor has signature (s,s) and content one half. -/
theorem central_normal_original_partition {n s j b : ℕ} (μ : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    Fintype.card (OriginalZeroContentAxes μ) = j + b ∧
      ∀ a : OriginalContentLevels μ, a.val = 1 / 2 ∧
        Fintype.card (OriginalPositiveContentAxes μ a) = s ∧
        Fintype.card (OriginalNegativeContentAxes μ a) = s := by
  obtain ⟨hp, hn, hz⟩ := central_normal_content_counts μ hlen hform
  refine ⟨?_, ?_⟩
  · simpa only [OriginalZeroContentAxes, Fintype.card_subtype] using hz
  · intro a
    have ha : a.val = 1 / 2 := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp a.property).1
      have hpositive := originalContentLevel_positive μ a
      rw [central_normal_signedContent μ hlen hform] at hi
      split_ifs at hi <;> norm_num at hi <;> linarith
    refine ⟨ha, ?_, ?_⟩
    · simpa only [OriginalPositiveContentAxes, Fintype.card_subtype, ha] using hp
    · simpa only [OriginalNegativeContentAxes, Fintype.card_subtype, ha, neg_div] using hn

/-- The central parameter has a single nonzero absolute-content level
when a mirrored pair is present, and none otherwise. -/
theorem central_normal_content_levels {n s j b : ℕ} (μ : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    originalPositiveContentLevels μ = if s = 0 then ∅ else {1 / 2} := by
  ext a
  by_cases hs : s = 0
  · rw [if_pos hs]
    simp only [Finset.notMem_empty, iff_false]
    intro ha
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
    have hp := (Finset.mem_filter.mp ha).2
    rw [central_normal_signedContent μ hlen hform] at hi
    simp only [hs, Nat.not_lt_zero, if_false, Nat.sub_zero, i.isLt, if_true, abs_zero] at hi
    linarith
  · rw [if_neg hs, Finset.mem_singleton]
    constructor
    · intro ha
      exact (central_normal_original_partition μ hlen hform).2 ⟨a, ha⟩ |>.1
    · rintro rfl
      let i : Fin n := ⟨0, by omega⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩, by norm_num⟩
      rw [central_normal_signedContent μ hlen hform, if_pos (show i.val < s by dsimp [i]; omega)]
      norm_num

end ClassicalFPP.SectionFour
