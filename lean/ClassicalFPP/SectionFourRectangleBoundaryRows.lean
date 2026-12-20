import ClassicalFPP.SectionFourRawInwardRows
import ClassicalFPP.SectionFourRawContentDatum
import ClassicalFPP.SectionFourRectangleBoundaryCounting

/-! Original row boundaries for a raw rectangle of content one half. -/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000

namespace ClassicalFPP.SectionFour

/-- A blocked raising boundary of a half-content rectangle meets an
adjacent coordinate of content one, whose absolute site occurs once. -/
theorem rectangle_positive_boundary_obstruction {n : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ) (i j : Fin n)
    (hi : signedContent μ i = 1 / 2) (hj : signedContent μ j = -(1 / 2))
    (hstep : site μ i + site μ j = 0)
    (hhead : ∀ x, x < i → signedContent μ i < signedContent μ x)
    (hblock : ¬ ∀ x, x < i → μ i < μ x) :
    ∃ x, x.val + 1 = i.val ∧ μ x = μ i ∧ signedContent μ x = 1 ∧
      (absoluteSites μ).count (site μ x).natAbs = 1 := by
  obtain ⟨x, hxi, he⟩ := (raiseStrict_or_adjacent_equal μ hμ i).resolve_left hblock
  have hyi := site_pos_of_signedContent_pos μ i (by rw [hi]; norm_num)
  have hyj := site_neg_of_signedContent_neg μ j (by rw [hj]; norm_num)
  have hs : site μ x = site μ i + 2 := by dsimp only [site]; omega
  let B := (site μ i).natAbs
  have hB : (B : ℤ) = site μ i := by dsimp [B]; rw [Int.natCast_natAbs, abs_of_pos hyi]
  have hJ : (site μ j).natAbs = B := by
    have h := Int.natCast_natAbs (site μ j)
    rw [abs_of_neg hyj] at h
    omega
  have hx : (site μ x).natAbs = B + 2 := by
    have h := Int.natCast_natAbs (site μ x)
    rw [abs_of_pos (by omega : 0 < site μ x)] at h
    omega
  have hij : i ≠ j := by intro h; subst j; omega
  have hcount := absoluteSites_count_ge_two μ B i j hij rfl hJ
  have hhalf : splitSymplecticContent (absoluteSites μ) B = 1 / 2 := by
    simpa only [signedContent_of_nonneg μ i hyi.le] using hi
  have hgt := hhead x (by change x.val < i.val; omega)
  rw [hi, signedContent_of_nonneg μ x (by omega), hx] at hgt
  obtain ⟨_, _, hc, hg⟩ := splitSymplecticContent_rectangle_next (absoluteSites μ) B hcount
    (hx ▸ site_mem_absoluteSites μ x) hhalf hgt
  refine ⟨x, hxi, he, ?_, by simpa [hx] using hc⟩
  rw [signedContent_of_nonneg μ x (by omega), hx, hg]

/-- The dual blocked lowering boundary meets an adjacent coordinate of
content minus one, again with a simple absolute site. -/
theorem rectangle_negative_boundary_obstruction {n : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ) (i j : Fin n)
    (hi : signedContent μ i = 1 / 2) (hj : signedContent μ j = -(1 / 2))
    (hstep : site μ i + site μ j = 0)
    (htail : ∀ x, j < x → signedContent μ x < signedContent μ j)
    (hblock : ¬ ∀ x, j < x → μ x < μ j) :
    ∃ x, j.val + 1 = x.val ∧ μ j = μ x ∧ signedContent μ x = -1 ∧
      (absoluteSites μ).count (site μ x).natAbs = 1 := by
  obtain ⟨x, hjx, he⟩ := (lowerStrict_or_adjacent_equal μ hμ j).resolve_left hblock
  have hyi := site_pos_of_signedContent_pos μ i (by rw [hi]; norm_num)
  have hyj := site_neg_of_signedContent_neg μ j (by rw [hj]; norm_num)
  have hs : site μ x = site μ j - 2 := by dsimp only [site]; omega
  let B := (site μ j).natAbs
  have hB : (B : ℤ) = -site μ j := by dsimp [B]; rw [Int.natCast_natAbs, abs_of_neg hyj]
  have hI : (site μ i).natAbs = B := by
    have h := Int.natCast_natAbs (site μ i)
    rw [abs_of_pos hyi] at h
    omega
  have hx : (site μ x).natAbs = B + 2 := by
    have h := Int.natCast_natAbs (site μ x)
    rw [abs_of_neg (by omega : site μ x < 0)] at h
    omega
  have hij : i ≠ j := by intro h; subst j; omega
  have hcount := absoluteSites_count_ge_two μ B i j hij hI rfl
  have hhalf : splitSymplecticContent (absoluteSites μ) B = 1 / 2 := by
    rw [signedContent_of_nonpos μ j hyj.le] at hj
    linarith
  have hgt := htail x (by change j.val < x.val; omega)
  rw [hj, signedContent_of_nonpos μ x (by omega), hx] at hgt
  have hgt' : 1 / 2 < splitSymplecticContent (absoluteSites μ) (B + 2) := by linarith
  obtain ⟨_, _, hc, hg⟩ := splitSymplecticContent_rectangle_next (absoluteSites μ) B hcount
    (hx ▸ site_mem_absoluteSites μ x) hhalf hgt'
  refine ⟨x, hjx, he, ?_, by simpa [hx] using hc⟩
  rw [signedContent_of_nonpos μ x (by omega), hx, hg]

private theorem rectangle_paired_step {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (a : ℝ) (ha : 0 < a)
    (hpq : (contentLevelIndexSet (signedContent μ) a).card =
      (contentLevelIndexSet (signedContent μ) (-a)).card)
    (i : Fin (contentLevelIndexSet (signedContent μ) a).card)
    (j : Fin (contentLevelIndexSet (signedContent μ) (-a)).card) (hij : i.val = j.val)
    (he : (contentLocalTwistedWeight (signedContent μ) a μ).top i =
      (contentLocalTwistedWeight (signedContent μ) a μ).bottom j) :
    site μ (contentLevelIndex (signedContent μ) a i) +
      site μ (contentNegativeLevelIndex (signedContent μ) a j) = 0 := by
  have ht := contentLocalTwistedWeight_top_site (signedContent μ) (signedContent_antitone μ hμ) a ha μ i
  have hb := contentLocalTwistedWeight_bottom_site (signedContent μ) (signedContent_antitone μ hμ) a ha μ j
  have hpqR : ((contentLevelIndexSet (signedContent μ) a).card : ℝ) =
      (contentLevelIndexSet (signedContent μ) (-a)).card := by exact_mod_cast hpq
  have hijR : (i.val : ℝ) = j.val := by exact_mod_cast hij
  dsimp only [unitaryTopSite, unitaryBottomSite] at ht hb
  have h : (site μ (contentLevelIndex (signedContent μ) a i) : ℝ) +
      site μ (contentNegativeLevelIndex (signedContent μ) a j) = 0 := by linarith
  exact_mod_cast h

/-- A raw rectangle of content one half either has a strict direction
in both original rows, or has an actual obstructing coordinate of
absolute content one and multiplicity one. -/
theorem rawRectangle_safe_direction_or_unit_content {n : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ)
    (d : UnitaryBlockDatum (contentLevelIndexSet (signedContent μ) (1 / 2)).card
      (contentLevelIndexSet (signedContent μ) (-(1 / 2))).card)
    (hd : d.IsValid) (k : Fin d.length) (hshape : (d.block k).shape = .rectangle)
    (hlocal : contentLocalTwistedWeight (signedContent μ) (1 / 2) μ = d.lowestWeight) :
    (∃ ε i j, d.lowestWeight.DirectionalStrict ε i j ∧
      match ε with
      | .plus =>
        (∀ x, x < contentLevelIndex (signedContent μ) (1 / 2) i →
          μ (contentLevelIndex (signedContent μ) (1 / 2) i) < μ x) ∧
        (∀ x, x < contentNegativeLevelIndex (signedContent μ) (1 / 2) j →
          μ (contentNegativeLevelIndex (signedContent μ) (1 / 2) j) < μ x)
      | .minus =>
        (∀ x, contentLevelIndex (signedContent μ) (1 / 2) i < x →
          μ x < μ (contentLevelIndex (signedContent μ) (1 / 2) i)) ∧
        (∀ x, contentNegativeLevelIndex (signedContent μ) (1 / 2) j < x →
          μ x < μ (contentNegativeLevelIndex (signedContent μ) (1 / 2) j))) ∨
    ∃ x, (signedContent μ x = 1 ∨ signedContent μ x = -1) ∧
      (absoluteSites μ).count (site μ x).natAbs = 1 := by
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨hpq, hdif⟩ := unitarySingleton_balanced_rows d hd
    (rawContentDatum_length_eq_one μ hμ (1 / 2) ha d hd hlocal k) k (Or.inl hshape)
  have hrow (u v) : d.lowestWeight.top u = d.lowestWeight.bottom v := by
    have hh := hdif u v
    simp only [UnitaryBlock.orientationOffset, hshape, mul_zero] at hh
    exact sub_eq_zero.mp hh
  have hp : 0 < (contentLevelIndexSet (signedContent μ) (1 / 2)).card := by
    rcases unitaryDatum_block_has_row d hd k with ⟨u, _⟩ | ⟨v, _⟩
    · exact lt_of_le_of_lt (Nat.zero_le _) u.isLt
    · rw [hpq]; exact lt_of_le_of_lt (Nat.zero_le _) v.isLt
  have hq : 0 < (contentLevelIndexSet (signedContent μ) (-(1 / 2))).card := by omega
  let i₀ : Fin (contentLevelIndexSet (signedContent μ) (1 / 2)).card := ⟨0, hp⟩
  let i₁ : Fin (contentLevelIndexSet (signedContent μ) (1 / 2)).card := ⟨(contentLevelIndexSet (signedContent μ) (1 / 2)).card - 1, by omega⟩
  let j₀ : Fin (contentLevelIndexSet (signedContent μ) (-(1 / 2))).card := ⟨0, hq⟩
  let j₁ : Fin (contentLevelIndexSet (signedContent μ) (-(1 / 2))).card := ⟨(contentLevelIndexSet (signedContent μ) (-(1 / 2))).card - 1, by omega⟩
  have hstep (u v) (huv : u.val = v.val) := rectangle_paired_step μ hμ (1 / 2) ha hpq u v huv
    (by rw [hlocal]; exact hrow u v)
  have h₀ := hstep i₀ j₀ rfl
  have h₁ := hstep i₁ j₁ (by dsimp [i₁, j₁]; omega)
  have hc := signedContent_antitone μ hμ
  have hphead := contentLevelIndex_head_strict (signedContent μ) hc (1 / 2) i₀ rfl
  have hptail := contentLevelIndex_tail_strict (signedContent μ) hc (1 / 2) i₁ (by dsimp [i₁]; omega)
  have hnhead := contentLevelIndex_head_strict (signedContent μ) hc (-(1 / 2)) j₁.rev
    (by simp only [Fin.val_rev]; dsimp [j₁]; omega)
  have hntail := contentLevelIndex_tail_strict (signedContent μ) hc (-(1 / 2)) j₀.rev
    (by simp only [Fin.val_rev]; dsimp [j₀]; omega)
  have hpval (u) := contentLevelIndex_level (signedContent μ) (1 / 2) u
  have hnval (v) := contentNegativeLevelIndex_level (signedContent μ) (1 / 2) v
  have hfree := pairedContent_strict_boundary μ hμ
    (contentLevelIndex (signedContent μ) (1 / 2) i₁)
    (contentNegativeLevelIndex (signedContent μ) (1 / 2) j₁)
    (by rw [hpval]; exact ha) (by rw [hpval, hnval])
    (by rw [h₁]; norm_num)
    (by simpa only [hpval] using hptail)
    (by simpa only [contentNegativeLevelIndex, contentLevelIndex_level] using hnhead)
  rcases hfree with hi | hj
  · by_cases ht : ∀ x, contentNegativeLevelIndex (signedContent μ) (1 / 2) j₀ < x →
        μ x < μ (contentNegativeLevelIndex (signedContent μ) (1 / 2) j₀)
    · refine Or.inl ⟨.minus, i₁, j₀, ?_, hi, ht⟩
      constructor
      · intro u hu; have := u.isLt; change i₁.val < u.val at hu; dsimp [i₁] at hu; omega
      · intro v hv; change v.val < j₀.val at hv; dsimp [j₀] at hv; omega
    · obtain ⟨x, _, _, hx, hm⟩ := rectangle_negative_boundary_obstruction μ hμ _ _
        (hpval i₀) (hnval j₀) h₀
        (by simpa only [contentNegativeLevelIndex, contentLevelIndex_level] using hntail) ht
      exact Or.inr ⟨x, Or.inr hx, hm⟩
  · by_cases ht : ∀ x, x < contentLevelIndex (signedContent μ) (1 / 2) i₀ →
        μ (contentLevelIndex (signedContent μ) (1 / 2) i₀) < μ x
    · refine Or.inl ⟨.plus, i₀, j₁, ?_, ht, hj⟩
      constructor
      · intro u hu; change u.val < i₀.val at hu; dsimp [i₀] at hu; omega
      · intro v hv; have := v.isLt; change j₁.val < v.val at hv; dsimp [j₁] at hv; omega
    · obtain ⟨x, _, _, hx, hm⟩ := rectangle_positive_boundary_obstruction μ hμ _ _
        (hpval i₀) (hnval j₀) h₀ (by simpa only [hpval] using hphead) ht
      exact Or.inr ⟨x, Or.inl hx, hm⟩

end ClassicalFPP.SectionFour
