import ClassicalFPP.SectionFourPlateauDecomposition

/-! Exterior multiplicities and endpoint separation for Lemma 4.6. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFour

theorem eq_of_same_positive_absoluteSite {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {i j : Fin n} (hi : 0 < site μ i) (hj : 0 < site μ j)
    (he : (site μ i).natAbs = (site μ j).natAbs) : i = j := by
  have ha := Int.natCast_natAbs (site μ i)
  have hb := Int.natCast_natAbs (site μ j)
  rw [abs_of_pos hi] at ha
  rw [abs_of_pos hj] at hb
  have hs : site μ i = site μ j := by omega
  rcases lt_trichotomy i j with h | h | h
  · have hh := site_spacing μ hμ h; omega
  · exact h
  · have hh := site_spacing μ hμ h; omega

theorem positiveExteriorSites_lower {n : ℕ} (μ : Fin n → ℤ) {p : ℕ}
    (hp : IsUpperPlateau μ p) {b : ℕ} (hb : b ∈ positiveExteriorSites μ p) :
    centralRank μ + 2 * p + 3 ≤ b := by
  unfold positiveExteriorSites segmentMultiset at hb
  simp only [Nat.zero_add] at hb
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hb
  have h := positive_exterior_site_bound μ hp
    ⟨i.val, by have := exterior_counts_le μ; have := i.isLt; omega⟩ i.isLt
  have hy := Int.natCast_natAbs
    (site μ ⟨i.val, by have := exterior_counts_le μ; have := i.isLt; omega⟩)
  rw [abs_of_pos (by omega)] at hy
  omega

theorem positiveExteriorSites_count_le_one {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {p : ℕ} (hp : IsUpperPlateau μ p) (b : ℕ) : (positiveExteriorSites μ p).count b ≤ 1 := by
  let f : Fin ((positiveIndices μ).card - p) → ℕ := fun i ↦
    (site μ ⟨i.val, by have := exterior_counts_le μ; have := i.isLt; omega⟩).natAbs
  have hf : Function.Injective f := by
    intro i j he
    have hi := positive_exterior_site_bound μ hp
      ⟨i.val, by have := exterior_counts_le μ; have := i.isLt; omega⟩ i.isLt
    have hj := positive_exterior_site_bound μ hp
      ⟨j.val, by have := exterior_counts_le μ; have := j.isLt; omega⟩ j.isLt
    have h := eq_of_same_positive_absoluteSite μ hμ (by omega) (by omega) he
    exact Fin.ext (congrArg (fun k : Fin n ↦ k.val) h)
  simpa only [positiveExteriorSites, segmentMultiset, Nat.zero_add, f] using
    Multiset.nodup_iff_count_le_one.mp (Multiset.Nodup.map hf Finset.univ.nodup) b

theorem excludedNegativeSites_lower {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (p : ℕ) {b : ℕ} (hb : b ∈ excludedNegativeSites μ p) :
    centralRank μ + 2 * p + 2 ≤ b := by
  unfold excludedNegativeSites segmentMultiset at hb
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hb
  let j : Fin (negativeIndices μ).card :=
    ⟨retainedNegativeCount μ p + i.val, by
      have := retainedNegativeCount_le μ p; have := i.isLt; omega⟩
  have h := monotone_prefix_card_iff (negativeSite μ) (negativeSite_monotone μ hμ)
    (centralRank μ + 2 * p + 1) j
  have hn : ¬ negativeSite μ j ≤ centralRank μ + 2 * p + 1 := by
    intro ht
    have hh := h.mp ht
    change retainedNegativeCount μ p + i.val < retainedNegativeCount μ p at hh
    omega
  change centralRank μ + 2 * p + 2 ≤ negativeSite μ j
  omega

theorem excludedNegativeSites_count_le_one {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (p b : ℕ) : (excludedNegativeSites μ p).count b ≤ 1 := by
  let f : Fin ((negativeIndices μ).card - retainedNegativeCount μ p) → ℕ := fun i ↦
    negativeSite μ ⟨retainedNegativeCount μ p + i.val, by
      have := retainedNegativeCount_le μ p; have := i.isLt; omega⟩
  have hf : Function.Injective f := by
    intro i j h
    have he := (negativeSite_strictMono μ hμ).injective h
    have hv := congrArg Fin.val he
    exact Fin.ext (by dsimp only at hv; omega)
  exact Multiset.nodup_iff_count_le_one.mp (Multiset.Nodup.map hf Finset.univ.nodup) b

theorem plateauExteriorSites_lower {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {p : ℕ} (hp : IsUpperPlateau μ p) {b : ℕ} (hb : b ∈ plateauExteriorSites μ p) :
    centralRank μ + 2 * p + 2 ≤ b := by
  rcases Multiset.mem_add.mp hb with hb | hb
  · have h := positiveExteriorSites_lower μ hp hb; omega
  · exact excludedNegativeSites_lower μ hμ p hb

theorem plateauExteriorSites_count_le_two {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {p : ℕ} (hp : IsUpperPlateau μ p) (b : ℕ) : (plateauExteriorSites μ p).count b ≤ 2 := by
  have h₁ := positiveExteriorSites_count_le_one μ hμ hp b
  have h₂ := excludedNegativeSites_count_le_one μ hμ p b
  change (positiveExteriorSites μ p + excludedNegativeSites μ p).count b ≤ 2
  rw [Multiset.count_add]
  omega

/-- At distance two beyond the plateau, the site belongs to the negative
row, has multiplicity one, and is separated from each retained partner by
the full negative-row spacing. -/
theorem plateauExteriorSites_near_boundary {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {p : ℕ} (hp : IsUpperPlateau μ p)
    (hb : centralRank μ + 2 * p + 2 ∈ plateauExteriorSites μ p) :
    (plateauExteriorSites μ p).count (centralRank μ + 2 * p + 2) = 1 ∧
      ∀ i : Fin (retainedNegativeCount μ p), retainedNegativeSite μ p i +
        2 * (retainedNegativeCount μ p - i.val) ≤ centralRank μ + 2 * p + 2 := by
  let b := centralRank μ + 2 * p + 2
  have hnpos : b ∉ positiveExteriorSites μ p := by
    intro h
    have hh := positiveExteriorSites_lower μ hp h
    dsimp only [b] at hh
    omega
  have hneg : b ∈ excludedNegativeSites μ p :=
    (Multiset.mem_add.mp hb).resolve_left hnpos
  have hcount : (excludedNegativeSites μ p).count b = 1 := by
    have hl := Multiset.count_pos.mpr hneg
    have hu := excludedNegativeSites_count_le_one μ hμ p b
    omega
  constructor
  · change (positiveExteriorSites μ p + excludedNegativeSites μ p).count b = 1
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnpos, zero_add, hcount]
  · unfold excludedNegativeSites segmentMultiset at hneg
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hneg
    let k : Fin (negativeIndices μ).card :=
      ⟨retainedNegativeCount μ p + j.val, by
        have := retainedNegativeCount_le μ p; have := j.isLt; omega⟩
    change negativeSite μ k = b at hj
    intro i
    have hs := negative_sites_spacing μ hμ (retainedNegativeIndex μ p i) k (by
      change i.val ≤ retainedNegativeCount μ p + j.val
      have := i.isLt; omega)
    change retainedNegativeSite μ p i + 2 * (retainedNegativeCount μ p + j.val - i.val) ≤
      negativeSite μ k at hs
    rw [hj] at hs
    change retainedNegativeSite μ p i + 2 * (retainedNegativeCount μ p - i.val) ≤ b
    omega

end ClassicalFPP.SectionFour
