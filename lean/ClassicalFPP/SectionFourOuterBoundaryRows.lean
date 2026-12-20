import ClassicalFPP.SectionFourInwardBoundaryRows

/-! The second original row inequality for an inward parallelogram change. -/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000

namespace ClassicalFPP.SectionFour

/-- Two consecutive occurring sites of equal positive content prevent
an increase of content at the next outward site. -/
theorem splitSymplecticContent_neighbor_outer_le (S : Multiset ℕ) (b : ℕ)
    (hb : b ∈ S) (hb₁ : b + 1 ∈ S) (hb₂ : b + 2 ∈ S)
    (heq : splitSymplecticContent S (b + 1) = splitSymplecticContent S b)
    (hp : 0 < splitSymplecticContent S b) :
    splitSymplecticContent S (b + 2) ≤ splitSymplecticContent S b := by
  have hraw (t : ℕ) (ht : 0 < splitSymplecticContent S t) :
      splitSymplecticContent S t = splitSymplecticRawContent S t := by
    change max 0 (splitSymplecticRawContent S t) = _
    exact max_eq_right ((lt_max_iff.mp ht).resolve_left (lt_irrefl 0)).le
  have hr₀ := hraw b hp
  have hr₁ := hraw (b + 1) (heq ▸ hp)
  have hrec := splitSymplecticRawContent_succ_difference S b hb hb₁
  have he : splitSymplecticRawContent S (b + 1) = splitSymplecticRawContent S b :=
    hr₁.symm.trans (heq.trans hr₀)
  have hsum : S.count b + S.count (b + 1) = 2 := by
    have h : (S.count b : ℝ) + S.count (b + 1) = 2 := by rw [he] at hrec; linarith
    exact_mod_cast h
  have hc₀ := Multiset.count_pos.mpr hb
  have hc₁ := Multiset.count_pos.mpr hb₁
  have hcount : S.count (b + 1) = 1 := by omega
  have hrec₂ := splitSymplecticRawContent_succ_difference S (b + 1) hb₁
    (by simpa only [Nat.add_assoc] using hb₂)
  rw [hcount] at hrec₂
  have hc₂ : (1 : ℝ) ≤ S.count (b + 2) := by exact_mod_cast Multiset.count_pos.mpr hb₂
  have hle : splitSymplecticRawContent S (b + 2) ≤ splitSymplecticContent S b := by
    rw [hr₀]
    norm_num only [Nat.cast_one] at hrec₂
    simp only [Nat.add_assoc] at hrec₂
    linarith
  exact max_le (le_max_left _ _) hle

/-- At the outer end of a positive parallelogram, the negative-content
coordinate can be lowered strictly. -/
theorem pairedContent_positive_step_negative_lowerStrict {n : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ) (i j : Fin n)
    (hp : 0 < signedContent μ i) (hpair : signedContent μ j = -signedContent μ i)
    (hstep : site μ i + site μ j = 1)
    (htail : ∀ a, j < a → signedContent μ a < signedContent μ j) :
    ∀ a, j < a → μ a < μ j := by
  rcases lowerStrict_or_adjacent_equal μ hμ j with hj | ⟨j', hjj', he⟩
  · exact hj
  exfalso
  have hn : signedContent μ j < 0 := by rw [hpair]; linarith
  have hyi := site_pos_of_signedContent_pos μ i hp
  have hyj := site_neg_of_signedContent_neg μ j hn
  have hs : site μ j' = site μ j - 2 := by dsimp only [site]; omega
  let B := (site μ i).natAbs
  let E := (site μ j).natAbs
  let S := absoluteSites μ
  have hB : (B : ℤ) = site μ i := by dsimp [B]; rw [Int.natCast_natAbs, abs_of_pos hyi]
  have hE : (E : ℤ) = -site μ j := by dsimp [E]; rw [Int.natCast_natAbs, abs_of_neg hyj]
  have hBE : B = E + 1 := by omega
  have hj' : (site μ j').natAbs = E + 2 := by
    have h := Int.natCast_natAbs (site μ j')
    rw [abs_of_neg (by omega : site μ j' < 0)] at h
    omega
  have hpos : 0 < splitSymplecticContent S E := by
    rw [signedContent_of_nonneg μ i hyi.le] at hp
    rw [signedContent_of_nonneg μ i hyi.le, signedContent_of_nonpos μ j hyj.le] at hpair
    linarith
  have hce : splitSymplecticContent S (E + 1) = splitSymplecticContent S E := by
    rw [← hBE]
    rw [signedContent_of_nonneg μ i hyi.le, signedContent_of_nonpos μ j hyj.le] at hpair
    linarith
  have hle := splitSymplecticContent_neighbor_outer_le S E (site_mem_absoluteSites μ j)
    (by simpa [← hBE] using site_mem_absoluteSites μ i) (hj' ▸ site_mem_absoluteSites μ j') hce hpos
  have hlt := htail j' (by change j.val < j'.val; omega)
  rw [signedContent_of_nonpos μ j' (by omega), signedContent_of_nonpos μ j hyj.le, hj'] at hlt
  exact (not_le_of_gt (neg_lt_neg_iff.mp hlt)) hle

theorem pairedContent_negative_step_positive_raiseStrict {n : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ) (i j : Fin n)
    (hp : 0 < signedContent μ i) (hpair : signedContent μ j = -signedContent μ i)
    (hstep : site μ i + site μ j = -1)
    (hhead : ∀ a, a < i → signedContent μ i < signedContent μ a) :
    ∀ a, a < i → μ i < μ a := by
  rcases raiseStrict_or_adjacent_equal μ hμ i with hi | ⟨i', hii', he⟩
  · exact hi
  exfalso
  have hn : signedContent μ j < 0 := by rw [hpair]; linarith
  have hyi := site_pos_of_signedContent_pos μ i hp
  have hyj := site_neg_of_signedContent_neg μ j hn
  have hs : site μ i' = site μ i + 2 := by dsimp only [site]; omega
  let B := (site μ i).natAbs
  let E := (site μ j).natAbs
  let S := absoluteSites μ
  have hB : (B : ℤ) = site μ i := by dsimp [B]; rw [Int.natCast_natAbs, abs_of_pos hyi]
  have hE : (E : ℤ) = -site μ j := by dsimp [E]; rw [Int.natCast_natAbs, abs_of_neg hyj]
  have hEB : E = B + 1 := by omega
  have hi' : (site μ i').natAbs = B + 2 := by
    have h := Int.natCast_natAbs (site μ i')
    rw [abs_of_pos (by omega : 0 < site μ i')] at h
    omega
  have hpos : 0 < splitSymplecticContent S B := by rwa [signedContent_of_nonneg μ i hyi.le] at hp
  have hce : splitSymplecticContent S (B + 1) = splitSymplecticContent S B := by
    rw [← hEB]
    rw [signedContent_of_nonneg μ i hyi.le, signedContent_of_nonpos μ j hyj.le] at hpair
    linarith
  have hle := splitSymplecticContent_neighbor_outer_le S B (site_mem_absoluteSites μ i)
    (by simpa [← hEB] using site_mem_absoluteSites μ j) (hi' ▸ site_mem_absoluteSites μ i') hce hpos
  have hlt := hhead i' (by change i'.val < i.val; omega)
  rw [signedContent_of_nonneg μ i' (by omega), signedContent_of_nonneg μ i hyi.le, hi'] at hlt
  exact (not_le_of_gt hlt) hle

end ClassicalFPP.SectionFour
