import ClassicalFPP.SectionFourPlateau

/-! Lemma 4.6: the retained positions form complete content blocks. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFour

theorem centralSites_content_le_half {n : ℕ} (μ : Fin n → ℤ) {b : ℕ}
    (hb : b ∈ centralSites μ) : splitSymplecticContent (absoluteSites μ) b ≤ 1 / 2 := by
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hb
  rw [← abs_signedContent]
  exact (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2

theorem plateauExterior_content_gt_half {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {p b : ℕ} (hp : IsUpperPlateau μ p) (hb : b ∈ plateauExteriorSites μ p) :
    1 / 2 < splitSymplecticContent (absoluteSites μ) b := by
  by_cases hp₀ : p = 0
  · have hq₀ : retainedNegativeCount μ p = 0 := by have := retainedNegativeCount_le_plateau μ hμ p; omega
    have hP : plateauPositiveSites μ p = 0 := by simp [plateauPositiveSites, hp₀]
    have hQ : plateauNegativeSites μ p = 0 := by simp [plateauNegativeSites, hq₀]
    have hfull := absoluteSites_plateau_decomposition μ hμ hp
    rw [hP, hQ, add_zero, add_zero] at hfull
    have he : plateauExteriorSites μ p = exteriorSites μ :=
      add_left_cancel (hfull.symm.trans (centralSites_add_exteriorSites μ).symm)
    rw [he] at hb
    unfold exteriorSites at hb
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hb
    rw [← abs_signedContent]
    exact lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2
  · obtain ⟨hpair, hm⟩ := plateau_exterior_gap μ hμ hp hb
    by_cases hq₀ : retainedNegativeCount μ p = 0
    · have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      rw [hq₀, Nat.cast_zero, sub_zero] at hm
      linarith
    · let i : Fin (retainedNegativeCount μ p) := ⟨0, by omega⟩
      exact (pairContent_ge_half μ hμ p i).trans_lt (hpair i)

/-- Every retained content is strictly smaller than every excluded
content. No hypothesis of separation is imposed on the original weight. -/
theorem plateau_retained_content_lt {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {p a b : ℕ} (hp : IsUpperPlateau μ p) (ha : a ∈ absoluteSites μ)
    (hcut : a ≤ centralRank μ + 2 * p + 1) (hb : b ∈ plateauExteriorSites μ p) :
    splitSymplecticContent (absoluteSites μ) a < splitSymplecticContent (absoluteSites μ) b := by
  obtain ⟨hpair, hm⟩ := plateau_exterior_gap μ hμ hp hb
  rw [absoluteSites_plateau_decomposition μ hμ hp] at ha
  rcases Multiset.mem_add.mp ha with ha | ha
  · rcases Multiset.mem_add.mp ha with ha | ha
    · rcases Multiset.mem_add.mp ha with ha | ha
      · exact (centralSites_content_le_half μ ha).trans_lt (plateauExterior_content_gt_half μ hμ hp hb)
      · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp ha
        by_cases hpaired : ∃ i, pairPosition μ p i = j.val + 1
        · obtain ⟨i, hi⟩ := hpaired
          have he := (plateau_pair_contents μ hμ hp i).1
          rw [hi] at he
          rw [he]
          exact hpair i
        · obtain ⟨E, hE⟩ := plateau_unmatched_enumeration μ hμ hp
          have hu : j.val + 1 ∈ unmatchedPositions μ p := by
            apply Finset.mem_sdiff.mpr
            refine ⟨Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩, ?_⟩
            intro hi
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hi
            exact hpaired ⟨i, hi⟩
          obtain ⟨k, hk⟩ := E.surjective ⟨j.val + 1, hu⟩
          have hkval : (E k).val = j.val + 1 := congrArg Subtype.val hk
          have he := hE k
          rw [hkval] at he
          rw [he]
          have hle : (k.val : ℝ) + 1 ≤ (p : ℝ) - retainedNegativeCount μ p := by
            have h : ((k.val + 1 : ℕ) : ℝ) ≤ ((p - retainedNegativeCount μ p : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt k.isLt
            simpa only [Nat.cast_add, Nat.cast_one,
              Nat.cast_sub (retainedNegativeCount_le_plateau μ hμ p)] using h
          exact hle.trans_lt hm
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
      rw [(plateau_pair_contents μ hμ hp i).2]
      exact hpair i
  · have hbound := plateauExteriorSites_lower μ hμ hp ha
    omega

/-- Equality of absolute contents cannot cross the actual plateau cut.
Thus the retained positions are unions of entire content blocks. -/
theorem plateau_complete_content_blocks {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {p : ℕ} (hp : IsUpperPlateau μ p) (i j : Fin n)
    (hi : (site μ i).natAbs ≤ centralRank μ + 2 * p + 1)
    (he : |signedContent μ i| = |signedContent μ j|) :
    (site μ j).natAbs ≤ centralRank μ + 2 * p + 1 := by
  by_contra hn
  have hj := site_mem_absoluteSites μ j
  rw [absoluteSites_plateau_decomposition μ hμ hp] at hj
  have hext : (site μ j).natAbs ∈ plateauExteriorSites μ p := by
    rcases Multiset.mem_add.mp hj with hj | hj
    · rcases Multiset.mem_add.mp hj with hj | hj
      · rcases Multiset.mem_add.mp hj with hj | hj
        · have h := centralSites_bound μ hμ hj; omega
        · obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hj
          have hk' := k.isLt
          change centralRank μ + 2 * (k.val + 1) = (site μ j).natAbs at hk
          omega
      · obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hj
        have h := (retainedNegativeSite_bounds μ hμ p k).2
        rw [hk] at h
        exact (hn h).elim
    · exact hj
  have hlt := plateau_retained_content_lt μ hμ hp (site_mem_absoluteSites μ i) hi hext
  rw [← abs_signedContent, ← abs_signedContent, he] at hlt
  exact lt_irrefl _ hlt

/-- The complete content assertion of Lemma 4.6, with the negative
partners selected directly from the original compact weight. -/
def IsPlateauContentNormalForm {n : ℕ} (μ : Fin n → ℤ) (p : ℕ) : Prop :=
  retainedNegativeCount μ p ≤ p ∧ StrictMono (pairPosition μ p) ∧
    (∀ i, 1 ≤ pairPosition μ p i ∧ pairPosition μ p i ≤ p ∧ pairParity μ p i ≤ 1 ∧
      retainedNegativeSite μ p i = centralRank μ + 2 * pairPosition μ p i + pairParity μ p i ∧
      splitSymplecticContent (absoluteSites μ) (centralRank μ + 2 * pairPosition μ p i) = pairContent μ p i ∧
      splitSymplecticContent (absoluteSites μ) (retainedNegativeSite μ p i) = pairContent μ p i) ∧
    (∃ E : Fin (p - retainedNegativeCount μ p) ≃o ↥(unmatchedPositions μ p),
      ∀ j, splitSymplecticContent (absoluteSites μ) (centralRank μ + 2 * (E j).val) = (j.val : ℝ) + 1) ∧
    ∀ i j : Fin n, (site μ i).natAbs ≤ centralRank μ + 2 * p + 1 →
      |signedContent μ i| = |signedContent μ j| → (site μ j).natAbs ≤ centralRank μ + 2 * p + 1

/-- Lemma 4.6 for every maximal plateau of the original dominant compact
weight, including the empty plateau and empty exterior tails. -/
theorem plateau_normal_form {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {p : ℕ} (hp : IsUpperPlateau μ p) : IsPlateauContentNormalForm μ p := by
  refine ⟨retainedNegativeCount_le_plateau μ hμ p, pairPosition_strictMono μ hμ p, ?_,
    plateau_unmatched_enumeration μ hμ hp, plateau_complete_content_blocks μ hμ hp⟩
  intro i
  obtain ⟨hl, hu, he, hx⟩ := pairPosition_bounds μ hμ p i
  obtain ⟨hP, hQ⟩ := plateau_pair_contents μ hμ hp i
  exact ⟨hl, hu, he, hx, hP, hQ⟩

theorem exists_plateau_normal_form {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) :
    ∃ p, IsUpperPlateau μ p ∧ IsPlateauContentNormalForm μ p := by
  obtain ⟨p, hp⟩ := exists_upperPlateau μ hμ
  exact ⟨p, hp, plateau_normal_form μ hμ hp⟩

end ClassicalFPP.SectionFour
