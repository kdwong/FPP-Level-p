import ClassicalFPP.SectionFourAmbientBoundaryChoice

/-! The larger terminal absolute site determines the safe inward row. -/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000

namespace ClassicalFPP.SectionFour

/-- At a positively oriented parallelogram boundary, the positive compact
row can be lowered strictly, including across zero-content coordinates. -/
theorem pairedContent_positive_step_lowerStrict {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i j : Fin n) (hp : 0 < signedContent μ i)
    (hpair : signedContent μ j = -signedContent μ i)
    (hstep : site μ i + site μ j = 1)
    (htop : ∀ a, i < a → signedContent μ a < signedContent μ i) :
    ∀ a, i < a → μ a < μ i := by
  rcases lowerStrict_or_adjacent_equal μ hμ i with hi | ⟨i', hii', hei⟩
  · exact hi
  exfalso
  have hn : signedContent μ j < 0 := by rw [hpair]; linarith
  have hyj := site_neg_of_signedContent_neg μ j hn
  obtain ⟨hyi, hsii'⟩ := positive_boundary_equal_sites μ i i' hii' hei hp
  let B := (site μ i).natAbs
  let E := (site μ j).natAbs
  let S := absoluteSites μ
  have hB : (B : ℤ) = site μ i := by
    dsimp [B]; rw [Int.natCast_natAbs, abs_of_pos (by omega : 0 < site μ i)]
  have hE : (E : ℤ) = -site μ j := by
    dsimp [E]; rw [Int.natCast_natAbs, abs_of_neg hyj]
  have hBE : B = E + 1 := by omega
  have hEn : 1 ≤ E := by omega
  have hi' : (site μ i').natAbs = E - 1 := by
    have h := Int.natCast_natAbs (site μ i')
    rw [abs_of_pos (by omega : 0 < site μ i')] at h
    omega
  have hpos : 0 < splitSymplecticContent S E := by
    rw [signedContent_of_nonpos μ j hyj.le,
      signedContent_of_nonneg μ i (by omega)] at hpair
    rw [signedContent_of_nonneg μ i (by omega)] at hp
    change 0 < splitSymplecticContent S B at hp
    linarith
  have heq : splitSymplecticContent S (E + 1) = splitSymplecticContent S E := by
    rw [signedContent_of_nonpos μ j hyj.le,
      signedContent_of_nonneg μ i (by omega)] at hpair
    rw [← hBE]
    linarith
  have hinner := splitSymplecticContent_neighbor_inner_ge S E hEn
    (hi' ▸ site_mem_absoluteSites μ i') (site_mem_absoluteSites μ j)
    (by simpa [← hBE] using site_mem_absoluteSites μ i) heq hpos
  have hlt := htop i' (by change i.val < i'.val; omega)
  rw [signedContent_of_nonneg μ i' (by omega),
    signedContent_of_nonneg μ i (by omega), hi'] at hlt
  have he : splitSymplecticContent S B = splitSymplecticContent S E := by simpa [hBE] using heq
  change splitSymplecticContent S (E - 1) < splitSymplecticContent S B at hlt
  rw [he] at hlt
  exact (not_le_of_gt hlt) hinner

theorem pairedContent_negative_step_raiseStrict {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i j : Fin n) (hp : 0 < signedContent μ i)
    (hpair : signedContent μ j = -signedContent μ i)
    (hstep : site μ i + site μ j = -1)
    (hbottom : ∀ a, a < j → signedContent μ j < signedContent μ a) :
    ∀ a, a < j → μ j < μ a := by
  rcases raiseStrict_or_adjacent_equal μ hμ j with hj | ⟨j', hj'j, hej⟩
  · exact hj
  exfalso
  have hn : signedContent μ j < 0 := by rw [hpair]; linarith
  have hyi := site_pos_of_signedContent_pos μ i hp
  obtain ⟨hyj, hsj'j⟩ := negative_boundary_equal_sites μ j' j hj'j hej hn
  let B := (site μ i).natAbs
  let E := (site μ j).natAbs
  let S := absoluteSites μ
  have hB : (B : ℤ) = site μ i := by
    dsimp [B]; rw [Int.natCast_natAbs, abs_of_pos hyi]
  have hE : (E : ℤ) = -site μ j := by
    dsimp [E]; rw [Int.natCast_natAbs, abs_of_neg (by omega : site μ j < 0)]
  have hEB : E = B + 1 := by omega
  have hBn : 1 ≤ B := by omega
  have hj' : (site μ j').natAbs = B - 1 := by
    have h := Int.natCast_natAbs (site μ j')
    rw [abs_of_neg (by omega : site μ j' < 0)] at h
    omega
  have hpos : 0 < splitSymplecticContent S B := by
    rwa [signedContent_of_nonneg μ i hyi.le] at hp
  have heq : splitSymplecticContent S (B + 1) = splitSymplecticContent S B := by
    rw [signedContent_of_nonneg μ i hyi.le,
      signedContent_of_nonpos μ j (by omega)] at hpair
    rw [← hEB]
    linarith
  have hinner := splitSymplecticContent_neighbor_inner_ge S B hBn
    (hj' ▸ site_mem_absoluteSites μ j') (site_mem_absoluteSites μ i)
    (by simpa [← hEB] using site_mem_absoluteSites μ j) heq hpos
  have hlt := hbottom j' (by change j'.val < j.val; omega)
  rw [signedContent_of_nonpos μ j' (by omega),
    signedContent_of_nonpos μ j (by omega), hj'] at hlt
  have he : splitSymplecticContent S E = splitSymplecticContent S B := by simpa [hEB] using heq
  change -splitSymplecticContent S E < -splitSymplecticContent S (B - 1) at hlt
  rw [he] at hlt
  exact (not_le_of_gt (neg_lt_neg_iff.mp hlt)) hinner

end ClassicalFPP.SectionFour
