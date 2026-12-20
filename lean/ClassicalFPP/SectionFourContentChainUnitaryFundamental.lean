import ClassicalFPP.SectionFourContentLevelBlockContents
import ClassicalFPP.SectionFourUnitaryContentChain

/-! Actual block contents in one chosen component form a fundamental datum. -/

noncomputable section
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

/-- Every original axis in the chosen absolute fibre occurs in one
of the two ordered unitary rows. -/
theorem contentLevelIndex_cover {n : ℕ} (s : Fin n → ℝ) (a : ℝ) (i : Fin n)
    (hi : |s i| = a) :
    (∃ t, contentLevelIndex s a t = i) ∨
      (∃ t, contentNegativeLevelIndex s a t = i) := by
  rcases (abs_eq (abs_nonneg (s i) |>.trans_eq hi)).mp hi with hp | hn
  · let hmem : i ∈ contentLevelIndexSet s a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    exact Or.inl ⟨((contentLevelIndexSet s a).orderIsoOfFin rfl).symm ⟨i, hmem⟩,
      congrArg Subtype.val (((contentLevelIndexSet s a).orderIsoOfFin rfl).apply_symm_apply ⟨i, hmem⟩)⟩
  · let hmem : i ∈ contentLevelIndexSet s (-a) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    let t := ((contentLevelIndexSet s (-a)).orderIsoOfFin rfl).symm ⟨i, hmem⟩
    refine Or.inr ⟨t.rev, ?_⟩
    simp only [contentNegativeLevelIndex, Fin.rev_rev]
    exact congrArg Subtype.val (((contentLevelIndexSet s (-a)).orderIsoOfFin rfl).apply_symm_apply ⟨i, hmem⟩)

/-- A nonempty valid block has a row of at least one sign. -/
theorem unitaryDatum_block_has_row {p q : ℕ} (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (k : Fin d.length) : (∃ i, d.topBlock i = k) ∨ (∃ j, d.bottomBlock j = k) := by
  by_contra hn
  have ht : (Finset.univ.filter (fun i ↦ d.topBlock i = k)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    exact fun i _ hi ↦ hn (Or.inl ⟨i, hi⟩)
  have hb : (Finset.univ.filter (fun i ↦ d.bottomBlock i = k)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    exact fun i _ hi ↦ hn (Or.inr ⟨i, hi⟩)
  have hpos := (hd.1 k).1
  rw [← hd.2.2.1 k, ← hd.2.2.2.1 k, ht, hb] at hpos
  simp at hpos

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
local notation "c" => signedContent μ
local notation "F" => contentChainGrading (signedContent μ)
local notation "s" => contentChainGrading (signedContent μ) ∘ signedContent μ
local notation "A" => positiveContentValues (signedContent μ)
variable (a : ℝ) (ha : 0 < a)
variable (d : UnitaryBlockDatum
    (contentLevelIndexSet (contentChainGrading (signedContent μ) ∘ signedContent μ) a).card
    (contentLevelIndexSet (contentChainGrading (signedContent μ) ∘ signedContent μ) (-a)).card)
  (hd : d.IsValid)
  (hlocal : contentLocalTwistedWeight
    (contentChainGrading (signedContent μ) ∘ signedContent μ) a μ = d.lowestWeight)
include hμ ha hd hlocal

private theorem top_center (i : Fin (contentLevelIndexSet s a).card) :
    (d.block (d.topBlock i)).content - contentLevelDelta s a =
      |c (contentLevelIndex s a i)| := by
  have hp := (contentChainGrading_pos_iff c (contentLevelIndex s a i)).mp
    (lt_of_lt_of_eq ha (contentLevelIndex_level s a i).symm)
  rw [abs_of_pos hp]
  exact contentLevelBlockContent_top_eq μ hμ F (contentChainGrading_monotone c)
    (contentChainGrading_odd c) a ha d hd hlocal i

private theorem bottom_center (i : Fin (contentLevelIndexSet s (-a)).card) :
    (d.block (d.bottomBlock i)).content - contentLevelDelta s a =
      |c (contentNegativeLevelIndex s a i)| := by
  have hn := contentChainGrading_neg_of_neg c (contentNegativeLevelIndex s a i)
    (lt_of_eq_of_lt (contentNegativeLevelIndex_level s a i) (neg_neg_of_pos ha))
  rw [abs_of_neg hn]
  exact contentLevelBlockContent_bottom_eq μ hμ F (contentChainGrading_monotone c)
    (contentChainGrading_odd c) a ha d hd hlocal i

/-- Every actual block centre belongs to the chosen component of the
original positive absolute contents. -/
theorem contentChainUnitary_center_mem (k : Fin d.length) :
    (d.block k).content - contentLevelDelta s a ∈ A ∧
      F ((d.block k).content - contentLevelDelta s a) = a := by
  rcases unitaryDatum_block_has_row d hd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [top_center μ hμ a ha d hd hlocal i]
    have hs : F |c (contentLevelIndex s a i)| = a := by
      rw [← oddMonotone_abs F (contentChainGrading_monotone c) (contentChainGrading_odd c)]
      change |s (contentLevelIndex s a i)| = a
      rw [contentLevelIndex_level s a i, abs_of_pos ha]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩, hs⟩
    have hp := (contentChainGrading_pos_iff c _).mp
      (show 0 < F (c (contentLevelIndex s a i)) by change 0 < s _; rw [contentLevelIndex_level s a i]; exact ha)
    exact abs_pos.mpr hp.ne'
  · rw [bottom_center μ hμ a ha d hd hlocal i]
    have hs : F |c (contentNegativeLevelIndex s a i)| = a := by
      rw [← oddMonotone_abs F (contentChainGrading_monotone c) (contentChainGrading_odd c)]
      change |s (contentNegativeLevelIndex s a i)| = a
      rw [contentNegativeLevelIndex_level s a i, abs_neg, abs_of_pos ha]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩, hs⟩
    by_contra hn
    have hz : |c (contentNegativeLevelIndex s a i)| = 0 := le_antisymm (le_of_not_gt hn) (abs_nonneg _)
    rw [hz, contentChainGrading_zero] at hs
    linarith

/-- The blocks cover every original absolute content in the chosen component. -/
theorem contentChainUnitary_center_cover (x : ℝ) (hx : x ∈ A) (hgrade : F x = a) :
    ∃ k, (d.block k).content - contentLevelDelta s a = x := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
  have hlevel : |s i| = a := by
    change |F (c i)| = a
    rw [oddMonotone_abs F (contentChainGrading_monotone c) (contentChainGrading_odd c), hi, hgrade]
  rcases contentLevelIndex_cover s a i hlevel with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨d.topBlock t, (top_center μ hμ a ha d hd hlocal t).trans (ht ▸ hi)⟩
  · exact ⟨d.bottomBlock t, (bottom_center μ hμ a ha d hd hlocal t).trans (ht ▸ hi)⟩

/-- A datum of the actual chosen component is fundamental; no separate
fundamentalness or projection assumption is required. -/
theorem contentChainUnitary_isFundamental (hexists : ∃ i : Fin n, |s i| = a) :
    d.IsFundamental := by
  obtain ⟨i, hi⟩ := hexists
  have hne : 0 < d.length := by
    rcases contentLevelIndex_cover s a i hi with ⟨t, _⟩ | ⟨t, _⟩
    · exact (Nat.zero_le _).trans_lt (d.topBlock t).isLt
    · exact (Nat.zero_le _).trans_lt (d.bottomBlock t).isLt
  exact unitaryDatum_isFundamental_of_chain_fibre d hd hne A
    (fun x hx ↦ (Finset.mem_filter.mp hx).2) (contentLevelDelta s a) a
    (fun k ↦ (contentChainUnitary_center_mem μ hμ a ha d hd hlocal k).1)
    (fun k ↦ (contentChainUnitary_center_mem μ hμ a ha d hd hlocal k).2)
    (contentChainUnitary_center_cover μ hμ a ha d hd hlocal)

end ClassicalFPP.SectionFour
