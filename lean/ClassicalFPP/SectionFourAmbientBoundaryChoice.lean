import ClassicalFPP.SectionFourCoarseBlockContents
import ClassicalFPP.SectionFourCoarseDirectionalRows
import ClassicalFPP.SectionFourContentBoundaryCounting

/-! Strict compact row boundaries at paired positive-content sites. -/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem site_antitone {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) : Antitone (site μ) := by
  intro i j hij
  have h := hμ hij
  dsimp only [site]
  omega

theorem lowerStrict_or_adjacent_equal {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (i : Fin n) :
    (∀ j, i < j → μ j < μ i) ∨
      ∃ j : Fin n, i.val + 1 = j.val ∧ μ i = μ j := by
  by_cases h : ∀ j, i < j → μ j < μ i
  · exact Or.inl h
  push_neg at h
  obtain ⟨k, hik, hk⟩ := h
  let j : Fin n := ⟨i.val + 1, by have := k.isLt; change i.val < k.val at hik; omega⟩
  have hij : i ≤ j := by change i.val ≤ i.val + 1; omega
  have hjk : j ≤ k := by change i.val + 1 ≤ k.val; exact hik
  exact Or.inr ⟨j, rfl, le_antisymm (hk.trans (hμ hjk)) (hμ hij)⟩

theorem raiseStrict_or_adjacent_equal {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (j : Fin n) :
    (∀ i, i < j → μ j < μ i) ∨
      ∃ i : Fin n, i.val + 1 = j.val ∧ μ i = μ j := by
  by_cases h : ∀ i, i < j → μ j < μ i
  · exact Or.inl h
  push_neg at h
  obtain ⟨k, hkj, hk⟩ := h
  let i : Fin n := ⟨j.val - 1, by have := j.isLt; change k.val < j.val at hkj; omega⟩
  have hki : k ≤ i := by change k.val ≤ j.val - 1; change k.val < j.val at hkj; omega
  have hij : i ≤ j := by change j.val - 1 ≤ j.val; omega
  refine Or.inr ⟨i, ?_, le_antisymm ((hμ hki).trans hk) (hμ hij)⟩
  change j.val - 1 + 1 = j.val
  change k.val < j.val at hkj
  omega

theorem site_excludes_adjacent_interval {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i j : Fin n) (hij : i.val + 1 = j.val) (a : ℤ)
    (ha : site μ j < a ∧ a < site μ i) : ∀ k, site μ k ≠ a := by
  intro k hk
  by_cases hki : k ≤ i
  · have h := site_antitone μ hμ hki
    rw [hk] at h
    omega
  · have hjk : j ≤ k := by change j.val ≤ k.val; change ¬k.val ≤ i.val at hki; omega
    have h := site_antitone μ hμ hjk
    rw [hk] at h
    omega

theorem absoluteSites_count_ge_two {n : ℕ} (μ : Fin n → ℤ) (b : ℕ)
    (i j : Fin n) (hij : i ≠ j)
    (hi : (site μ i).natAbs = b) (hj : (site μ j).natAbs = b) :
    2 ≤ (absoluteSites μ).count b := by
  have hsub : {i, j} ⊆ Finset.univ.filter (fun k ↦ b = (site μ k).natAbs) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [hi, hj]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hij] at hcard
  simpa only [absoluteSites, Multiset.count_map, ← Finset.filter_val, Finset.card_def] using hcard

private theorem content_two_zero_of_zero_mem (S : Multiset ℕ) (h0 : 0 ∈ S) :
    splitSymplecticContent S 2 = 0 := by
  have hc : 1 ≤ (S.filter (· < 2)).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨0, Multiset.mem_filter.mpr ⟨h0, by decide⟩⟩
  have hr : (1 : ℝ) ≤ (S.filter (· < 2)).card := by exact_mod_cast hc
  apply max_eq_left
  have ht := Nat.cast_nonneg (α := ℝ) (S.count 2 - 1)
  norm_num only [Nat.cast_ofNat]
  linarith

private theorem positive_content_ge_two (S : Multiset ℕ) (b : ℕ)
    (hb : 0 < splitSymplecticContent S b) : 2 ≤ b := by
  by_contra hn
  have hr : (b : ℝ) ≤ 1 := by exact_mod_cast (show b ≤ 1 by omega)
  have hc := Nat.cast_nonneg (α := ℝ) (S.filter (· < b)).card
  have ht := Nat.cast_nonneg (α := ℝ) (S.count b - 1)
  have hz : splitSymplecticContent S b = 0 := max_eq_left (by linarith)
  rw [hz] at hb
  exact (lt_irrefl 0) hb

/-- An equality immediately below a positive-content coordinate occurs
at a positive site at least three, and lowers the site by exactly two. -/
theorem positive_boundary_equal_sites {n : ℕ} (μ : Fin n → ℤ)
    (i j : Fin n) (hij : i.val + 1 = j.val) (heq : μ i = μ j)
    (hp : 0 < signedContent μ i) :
    3 ≤ site μ i ∧ site μ j = site μ i - 2 := by
  have hy := site_pos_of_signedContent_pos μ i hp
  have hg : 0 < splitSymplecticContent (absoluteSites μ) (site μ i).natAbs := by
    rwa [signedContent_of_nonneg μ i hy.le] at hp
  have hb := positive_content_ge_two (absoluteSites μ) _ hg
  have ha := Int.natCast_natAbs (site μ i)
  rw [abs_of_pos hy] at ha
  have hs : site μ j = site μ i - 2 := by dsimp only [site]; omega
  refine ⟨?_, hs⟩
  by_contra hn
  have htwo : site μ i = 2 := by omega
  have hz : 0 ∈ absoluteSites μ := by
    have hj := site_mem_absoluteSites μ j
    simpa only [hs, htwo, sub_self, Int.natAbs_zero] using hj
  have hzero := content_two_zero_of_zero_mem (absoluteSites μ) hz
  have hnat : (site μ i).natAbs = 2 := by rw [htwo]; rfl
  rw [hnat, hzero] at hg
  exact (lt_irrefl 0) hg

theorem negative_boundary_equal_sites {n : ℕ} (μ : Fin n → ℤ)
    (i j : Fin n) (hij : i.val + 1 = j.val) (heq : μ i = μ j)
    (hn : signedContent μ j < 0) :
    site μ j ≤ -3 ∧ site μ i = site μ j + 2 := by
  have hy := site_neg_of_signedContent_neg μ j hn
  have hg : 0 < splitSymplecticContent (absoluteSites μ) (site μ j).natAbs := by
    rw [signedContent_of_nonpos μ j hy.le] at hn
    linarith
  have hb := positive_content_ge_two (absoluteSites μ) _ hg
  have ha := Int.natCast_natAbs (site μ j)
  rw [abs_of_neg hy] at ha
  have hs : site μ i = site μ j + 2 := by dsimp only [site]; omega
  refine ⟨?_, hs⟩
  by_contra hp
  have htwo : site μ j = -2 := by omega
  have hz : 0 ∈ absoluteSites μ := by
    have hi := site_mem_absoluteSites μ i
    simpa only [hs, htwo, neg_add_cancel, Int.natAbs_zero] using hi
  have hzero := content_two_zero_of_zero_mem (absoluteSites μ) hz
  have hnat : (site μ j).natAbs = 2 := by rw [htwo]; rfl
  rw [hnat, hzero] at hg
  exact (lt_irrefl 0) hg

/-- At paired terminal sites of the same positive content, at least one
of the two compact rows has a strict inward boundary. -/
theorem pairedContent_strict_boundary {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i j : Fin n) (hp : 0 < signedContent μ i)
    (hpair : signedContent μ j = -signedContent μ i)
    (hclose : |site μ i + site μ j| ≤ 1)
    (htop : ∀ a, i < a → signedContent μ a < signedContent μ i)
    (hbottom : ∀ a, a < j → signedContent μ j < signedContent μ a) :
    (∀ a, i < a → μ a < μ i) ∨ (∀ a, a < j → μ j < μ a) := by
  rcases lowerStrict_or_adjacent_equal μ hμ i with hi | ⟨i', hii', hei⟩
  · exact Or.inl hi
  rcases raiseStrict_or_adjacent_equal μ hμ j with hj | ⟨j', hj'j, hej⟩
  · exact Or.inr hj
  exfalso
  have hn : signedContent μ j < 0 := by rw [hpair]; linarith
  obtain ⟨hyi, hsii'⟩ := positive_boundary_equal_sites μ i i' hii' hei hp
  obtain ⟨hyj, hsj'j⟩ := negative_boundary_equal_sites μ j' j hj'j hej hn
  let B := (site μ i).natAbs
  let E := (site μ j).natAbs
  let S := absoluteSites μ
  have hB : (B : ℤ) = site μ i := by
    dsimp [B]
    rw [Int.natCast_natAbs, abs_of_pos (by omega : 0 < site μ i)]
  have hE : (E : ℤ) = -site μ j := by
    dsimp [E]
    rw [Int.natCast_natAbs, abs_of_neg (by omega : site μ j < 0)]
  have hBn : 3 ≤ B := by omega
  have hEn : 3 ≤ E := by omega
  have hi' : (site μ i').natAbs = B - 2 := by
    have h := Int.natCast_natAbs (site μ i')
    rw [abs_of_pos (by omega : 0 < site μ i')] at h
    omega
  have hj' : (site μ j').natAbs = E - 2 := by
    have h := Int.natCast_natAbs (site μ j')
    rw [abs_of_neg (by omega : site μ j' < 0)] at h
    omega
  have hpos : 0 < splitSymplecticContent S B := by
    rwa [signedContent_of_nonneg μ i (by omega)] at hp
  have heq : splitSymplecticContent S E = splitSymplecticContent S B := by
    rw [signedContent_of_nonneg μ i (by omega),
      signedContent_of_nonpos μ j (by omega)] at hpair
    linarith
  have hinnerB : splitSymplecticContent S (B - 2) < splitSymplecticContent S B := by
    have h := htop i' (by change i.val < i'.val; omega)
    rw [signedContent_of_nonneg μ i' (by omega), signedContent_of_nonneg μ i (by omega), hi'] at h
    exact h
  have hinnerE : splitSymplecticContent S (E - 2) < splitSymplecticContent S E := by
    have h := hbottom j' (by change j'.val < j.val; omega)
    rw [signedContent_of_nonpos μ j' (by omega), signedContent_of_nonpos μ j (by omega), hj'] at h
    linarith
  have hmemB : B ∈ S := site_mem_absoluteSites μ i
  have hmemE : E ∈ S := site_mem_absoluteSites μ j
  have hmemBi : B - 2 ∈ S := hi' ▸ site_mem_absoluteSites μ i'
  have hmemEj : E - 2 ∈ S := hj' ▸ site_mem_absoluteSites μ j'
  have hcases : B = E ∨ B = E + 1 ∨ E = B + 1 := by
    rw [abs_le] at hclose
    omega
  rcases hcases with hBE | hBE | hEB
  · have hij : i ≠ j := by intro h; rw [h] at hyi; omega
    have hij' : i' ≠ j' := by intro h; rw [h] at hsii'; omega
    have hcB : 2 ≤ S.count B := absoluteSites_count_ge_two μ B i j hij rfl (by simpa [hBE, E])
    have hcBi : 2 ≤ S.count (B - 2) :=
      absoluteSites_count_ge_two μ (B - 2) i' j' hij' hi' (by simpa [hBE] using hj')
    have hmiddle : S.count (B - 1) = 0 := by
      apply Multiset.count_eq_zero.mpr
      rintro hm
      obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hm
      have ha' : (site μ a).natAbs = (((B - 1 : ℕ) : ℤ)).natAbs := by simpa using ha
      rcases Int.natAbs_eq_natAbs_iff.mp ha' with ha | ha
      · exact site_excludes_adjacent_interval μ hμ i i' hii' _ (by omega) a ha
      · exact site_excludes_adjacent_interval μ hμ j' j hj'j _ (by omega) a ha
    exact (not_le_of_gt hinnerB)
      (splitSymplecticContent_double_inner_ge S B (by omega) hcB hcBi hmiddle)
  · have hinner := splitSymplecticContent_neighbor_inner_ge S E (by omega)
      (by simpa [hBE, Nat.add_sub_assoc (by omega : 1 ≤ E)] using hmemBi)
      hmemE (by simpa [hBE] using hmemB) (by simpa [hBE] using heq.symm)
      (by rw [heq]; exact hpos)
    have ht : E - 1 = B - 2 := by omega
    rw [ht, heq] at hinner
    exact (not_le_of_gt hinnerB) hinner
  · have hinner := splitSymplecticContent_neighbor_inner_ge S B (by omega)
      (by simpa [hEB, Nat.add_sub_assoc (by omega : 1 ≤ B)] using hmemEj)
      hmemB (by simpa [hEB] using hmemE) (by simpa [hEB] using heq) hpos
    have ht : B - 1 = E - 2 := by omega
    rw [ht, ← heq] at hinner
    exact (not_le_of_gt hinnerE) hinner

/-- Strictness at a negative-content boundary propagates toward larger
absolute contents, once the local row is strict. -/
theorem raiseStrict_propagates_on_negative {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (j₀ j : Fin n) (hj₀ : signedContent μ j₀ < 0)
    (h₀ : ∀ a, a < j₀ → μ j₀ < μ a) (hvalue : μ j ≤ μ j₀)
    (hlocal : ∀ a, a < j → signedContent μ a < 0 → μ j < μ a) :
    ∀ a, a < j → μ j < μ a := by
  intro a ha
  by_cases hc : signedContent μ a < 0
  · exact hlocal a ha hc
  · have haj₀ : a < j₀ := by
      by_contra hn
      have h := signedContent_antitone μ hμ (le_of_not_gt hn)
      linarith
    exact hvalue.trans_lt (h₀ a haj₀)

theorem lowerStrict_propagates_on_positive {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i₀ i : Fin n) (hi₀ : 0 < signedContent μ i₀)
    (h₀ : ∀ a, i₀ < a → μ a < μ i₀) (hvalue : μ i₀ ≤ μ i)
    (hlocal : ∀ a, i < a → 0 < signedContent μ a → μ a < μ i) :
    ∀ a, i < a → μ a < μ i := by
  intro a ha
  by_cases hc : 0 < signedContent μ a
  · exact hlocal a ha hc
  · have hi₀a : i₀ < a := by
      by_contra hn
      have h := signedContent_antitone μ hμ (le_of_not_gt hn)
      linarith
    exact (h₀ a hi₀a).trans_le hvalue

end ClassicalFPP.SectionFour
