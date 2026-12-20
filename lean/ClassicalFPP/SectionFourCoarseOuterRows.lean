import ClassicalFPP.SectionFourUnfolding
import ClassicalFPP.SectionFourCoarseFoldedWeight
import ClassicalFPP.SectionFourCoarseContentGrading

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFour

private theorem adjacent_integral_gap {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (a : Fin n) (hgap : 1 < signedContent μ a.castSucc - signedContent μ a.succ) :
    μ a.succ + 1 ≤ μ a.castSucc := by
  have hb := adjacent_content_bound μ hμ a
  have hr : (μ a.succ : ℝ) < μ a.castSucc := by linarith
  have hz : μ a.succ < μ a.castSucc := by exact_mod_cast hr
  omega

/-- Local order on the two nonzero sign sets controls a raised pair
provided the raised negative-content coordinate has content below -1. -/
theorem raisedPair_dominant_of_coarse_rows {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (i j : Fin (n + 1))
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < -1)
    (hpos : AntitoneOn (raisedPair μ i j) {a | 0 < signedContent μ a})
    (hneg : AntitoneOn (raisedPair μ i j) {a | signedContent μ a < 0}) :
    Antitone (raisedPair μ i j) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro a
  have hc := signedContent_antitone μ hμ (Fin.castSucc_le_succ a)
  by_cases hbp : 0 < signedContent μ a.succ
  · exact hpos (lt_of_lt_of_le hbp hc) hbp (Fin.castSucc_le_succ a)
  by_cases han : signedContent μ a.castSucc < 0
  · exact hneg han (lt_of_le_of_lt hc han) (Fin.castSucc_le_succ a)
  have hbi : a.succ ≠ i := by intro h; exact hbp (h.symm ▸ hp)
  have hd := hμ (Fin.castSucc_le_succ a)
  by_cases hbj : a.succ = j
  · have hg : 1 < signedContent μ a.castSucc - signedContent μ a.succ := by
      rw [hbj]
      linarith [le_of_not_gt han]
    have hgap := adjacent_integral_gap μ hμ a hg
    simp only [raisedPair, if_neg hbi, if_pos hbj, add_zero]
    split_ifs <;> omega
  · simp only [raisedPair, if_neg hbi, if_neg hbj, add_zero]
    split_ifs <;> omega

/-- Local order on the two nonzero sign sets controls a lowered pair
provided the lowered positive-content coordinate has content above 1. -/
theorem loweredPair_dominant_of_coarse_rows {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (i j : Fin (n + 1))
    (hp : 1 < signedContent μ i) (hn : signedContent μ j < 0)
    (hpos : AntitoneOn (loweredPair μ i j) {a | 0 < signedContent μ a})
    (hneg : AntitoneOn (loweredPair μ i j) {a | signedContent μ a < 0}) :
    Antitone (loweredPair μ i j) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro a
  have hc := signedContent_antitone μ hμ (Fin.castSucc_le_succ a)
  by_cases hbp : 0 < signedContent μ a.succ
  · exact hpos (lt_of_lt_of_le hbp hc) hbp (Fin.castSucc_le_succ a)
  by_cases han : signedContent μ a.castSucc < 0
  · exact hneg han (lt_of_le_of_lt hc han) (Fin.castSucc_le_succ a)
  have haj : a.castSucc ≠ j := by
    intro h
    have ha := le_of_not_gt han
    rw [h] at ha
    linarith
  have hd := hμ (Fin.castSucc_le_succ a)
  by_cases hai : a.castSucc = i
  · have hg : 1 < signedContent μ a.castSucc - signedContent μ a.succ := by
      rw [hai]
      linarith [le_of_not_gt hbp]
    have hgap := adjacent_integral_gap μ hμ a hg
    simp only [loweredPair, if_pos hai, if_neg haj, sub_zero]
    split_ifs <;> omega
  · simp only [loweredPair, if_neg hai, if_neg haj, sub_zero]
    split_ifs <;> omega

private theorem level_index_surjective {n : ℕ} (s : Fin n → ℝ) (a : ℝ)
    (x : Fin n) (hx : s x = a) :
    ∃ t, contentLevelIndex s a t = x := by
  let S := contentLevelIndexSet s a
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  refine ⟨(S.orderIsoOfFin rfl).symm ⟨x, hxS⟩, ?_⟩
  exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxS⟩)

private theorem negative_level_index_surjective {n : ℕ} (s : Fin n → ℝ) (a : ℝ)
    (x : Fin n) (hx : s x = -a) :
    ∃ t, contentNegativeLevelIndex s a t = x := by
  obtain ⟨t, ht⟩ := level_index_surjective s (-a) x hx
  refine ⟨t.rev, ?_⟩
  simpa only [contentNegativeLevelIndex, Fin.rev_rev] using ht

/-- Dominance on an actual unitary factor gives the original order on
both chosen grading fibres, with all exterior contributions retained. -/
theorem contentLocal_weight_antitone_on_levels {n : ℕ} (s : Fin n → ℝ)
    (a : ℝ) (ha : 0 < a) (ν : Fin n → ℤ)
    (hν : (contentLocalTwistedWeight s a ν).IsDominantIntegral) :
    AntitoneOn ν {x | s x = a} ∧ AntitoneOn ν {x | s x = -a} := by
  constructor
  · intro x hx y hy hxy
    obtain ⟨u, rfl⟩ := level_index_surjective s a x hx
    obtain ⟨v, rfl⟩ := level_index_surjective s a y hy
    have h := hν.1 ((contentLevelIndex s a).le_iff_le.mp hxy)
    dsimp only [contentLocalTwistedWeight] at h
    rw [symplecticRadicalWeightCoefficient_positive_level s a ha _ (contentLevelIndex_level s a v),
      symplecticRadicalWeightCoefficient_positive_level s a ha _ (contentLevelIndex_level s a u)] at h
    push_cast at h
    exact_mod_cast (by linarith :
      (ν (contentLevelIndex s a v) : ℝ) ≤ ν (contentLevelIndex s a u))
  · intro x hx y hy hxy
    obtain ⟨u, rfl⟩ := negative_level_index_surjective s a x hx
    obtain ⟨v, rfl⟩ := negative_level_index_surjective s a y hy
    have huv : v ≤ u := Fin.rev_le_rev.mp ((contentLevelIndex s (-a)).le_iff_le.mp hxy)
    have h := hν.2.1 huv
    dsimp only [contentLocalTwistedWeight] at h
    rw [symplecticRadicalWeightCoefficient_negative_level s a ha _ (contentNegativeLevelIndex_level s a u),
      symplecticRadicalWeightCoefficient_negative_level s a ha _ (contentNegativeLevelIndex_level s a v)] at h
    push_cast at h
    exact_mod_cast (by linarith :
      (ν (contentNegativeLevelIndex s a v) : ℝ) ≤ ν (contentNegativeLevelIndex s a u))

/-- Specialization to the merged positive and negative content levels. -/
theorem coarse_local_weight_antitone_on_levels {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1) (ν : Fin n → ℤ)
    (hν : (contentLocalTwistedWeight s 1 ν).IsDominantIntegral) :
    AntitoneOn ν {x | s x = 1} ∧ AntitoneOn ν {x | s x = -1} :=
  contentLocal_weight_antitone_on_levels s 1 zero_lt_one ν hν

/-- The local unitary order gives the original order on the positive
and negative signed-content sets. -/
theorem coarse_local_weight_antitone_on_signs {n : ℕ} (μ ν : Fin n → ℤ)
    (hν : (contentLocalTwistedWeight (signContentGrading (signedContent μ)) 1 ν).IsDominantIntegral) :
    AntitoneOn ν {x | 0 < signedContent μ x} ∧
      AntitoneOn ν {x | signedContent μ x < 0} := by
  have h := coarse_local_weight_antitone_on_levels (signContentGrading (signedContent μ))
    (signContentGrading_values _) ν hν
  exact ⟨fun _ hx _ hy hxy ↦ h.1 (Real.sign_of_pos hx) (Real.sign_of_pos hy) hxy,
    fun _ hx _ hy hxy ↦ h.2 (Real.sign_of_neg hx) (Real.sign_of_neg hy) hxy⟩

/-- A raised merged-unitary weight satisfies every ambient outer row
inequality when the negative-content coordinate is below -1. -/
theorem raisedPair_outer_rows_of_coarse_weight {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (i j : Fin (n + 1))
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < -1)
    (hlocal : (contentLocalTwistedWeight (signContentGrading (signedContent μ)) 1
      (raisedPair μ i j)).IsDominantIntegral) : IsFoldedRowDominant μ (raisedPair μ i j) := by
  have hrows := coarse_local_weight_antitone_on_signs μ (raisedPair μ i j) hlocal
  have hd := raisedPair_dominant_of_coarse_rows μ hμ i j hp hn hrows.1 hrows.2
  exact ⟨hd.antitoneOn _, hd.antitoneOn _⟩

/-- A lowered merged-unitary weight satisfies every ambient outer row
inequality when the positive-content coordinate is above 1. -/
theorem loweredPair_outer_rows_of_coarse_weight {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (i j : Fin (n + 1))
    (hp : 1 < signedContent μ i) (hn : signedContent μ j < 0)
    (hlocal : (contentLocalTwistedWeight (signContentGrading (signedContent μ)) 1
      (loweredPair μ i j)).IsDominantIntegral) : IsFoldedRowDominant μ (loweredPair μ i j) := by
  have hrows := coarse_local_weight_antitone_on_signs μ (loweredPair μ i j) hlocal
  have hd := loweredPair_dominant_of_coarse_rows μ hμ i j hp hn hrows.1 hrows.2
  exact ⟨hd.antitoneOn _, hd.antitoneOn _⟩

end ClassicalFPP.SectionFour
