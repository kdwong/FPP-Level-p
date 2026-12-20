import ClassicalFPP.SectionFourRawInwardRows
import ClassicalFPP.SectionFourRawContentDatum

/-! A simple original site cannot belong to a raw rectangular block. -/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000

namespace ClassicalFPP.SectionFour

/-- Every original site belonging to a positive raw rectangular block
has an opposite-site partner, with the full original multiplicity retained. -/
theorem rawRectangle_absoluteSite_repeated {n : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ) (a : ℝ) (ha : 0 < a)
    (d : UnitaryBlockDatum (contentLevelIndexSet (signedContent μ) a).card
      (contentLevelIndexSet (signedContent μ) (-a)).card)
    (hd : d.IsValid) (k : Fin d.length) (hshape : (d.block k).shape = .rectangle)
    (hlocal : contentLocalTwistedWeight (signedContent μ) a μ = d.lowestWeight)
    (x : Fin n) (hx : signedContent μ x = a ∨ signedContent μ x = -a) :
    2 ≤ (absoluteSites μ).count (site μ x).natAbs := by
  obtain ⟨hpq, hdif⟩ := unitarySingleton_balanced_rows d hd
    (rawContentDatum_length_eq_one μ hμ a ha d hd hlocal k) k (Or.inl hshape)
  have hrow (u v) : (contentLocalTwistedWeight (signedContent μ) a μ).top u =
      (contentLocalTwistedWeight (signedContent μ) a μ).bottom v := by
    rw [hlocal]
    have hh := hdif u v
    simp only [UnitaryBlock.orientationOffset, hshape, mul_zero] at hh
    exact sub_eq_zero.mp hh
  have hpair (u : Fin (contentLevelIndexSet (signedContent μ) a).card)
      (v : Fin (contentLevelIndexSet (signedContent μ) (-a)).card) (huv : u.val = v.val) :
      2 ≤ (absoluteSites μ).count (site μ (contentLevelIndex (signedContent μ) a u)).natAbs ∧
      2 ≤ (absoluteSites μ).count (site μ (contentNegativeLevelIndex (signedContent μ) a v)).natAbs := by
    have ht := contentLocalTwistedWeight_top_site (signedContent μ) (signedContent_antitone μ hμ) a ha μ u
    have hb := contentLocalTwistedWeight_bottom_site (signedContent μ) (signedContent_antitone μ hμ) a ha μ v
    have hpqR : ((contentLevelIndexSet (signedContent μ) a).card : ℝ) =
        (contentLevelIndexSet (signedContent μ) (-a)).card := by exact_mod_cast hpq
    have huvR : (u.val : ℝ) = v.val := by exact_mod_cast huv
    have he := hrow u v
    dsimp only [unitaryTopSite, unitaryBottomSite] at ht hb
    have hsR : (site μ (contentLevelIndex (signedContent μ) a u) : ℝ) +
        site μ (contentNegativeLevelIndex (signedContent μ) a v) = 0 := by linarith
    have hs : site μ (contentLevelIndex (signedContent μ) a u) +
        site μ (contentNegativeLevelIndex (signedContent μ) a v) = 0 := by exact_mod_cast hsR
    have hi := site_pos_of_signedContent_pos μ (contentLevelIndex (signedContent μ) a u)
      (by rw [contentLevelIndex_level (signedContent μ) a u]; exact ha)
    have hj := site_neg_of_signedContent_neg μ (contentNegativeLevelIndex (signedContent μ) a v)
      (by rw [contentNegativeLevelIndex_level (signedContent μ) a v]; linarith)
    have hne : contentLevelIndex (signedContent μ) a u ≠ contentNegativeLevelIndex (signedContent μ) a v := by
      intro hh; rw [hh] at hi; omega
    have hh₁ := Int.natCast_natAbs (site μ (contentLevelIndex (signedContent μ) a u))
    have hh₂ := Int.natCast_natAbs (site μ (contentNegativeLevelIndex (signedContent μ) a v))
    rw [abs_of_pos hi] at hh₁
    rw [abs_of_neg hj] at hh₂
    have habs : (site μ (contentLevelIndex (signedContent μ) a u)).natAbs =
        (site μ (contentNegativeLevelIndex (signedContent μ) a v)).natAbs := by omega
    have hc := absoluteSites_count_ge_two μ _ _ _ hne rfl habs.symm
    exact ⟨hc, habs ▸ hc⟩
  rcases hx with hx | hx
  · let S := contentLevelIndexSet (signedContent μ) a
    have hmem : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    let u := (S.orderIsoOfFin rfl).symm ⟨x, hmem⟩
    have hu : contentLevelIndex (signedContent μ) a u = x :=
      congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hmem⟩)
    let v : Fin (contentLevelIndexSet (signedContent μ) (-a)).card := ⟨u.val, by rw [← hpq]; exact u.isLt⟩
    simpa only [hu] using (hpair u v rfl).1
  · let S := contentLevelIndexSet (signedContent μ) (-a)
    have hmem : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    let w := (S.orderIsoOfFin rfl).symm ⟨x, hmem⟩
    let v := w.rev
    have hv : contentNegativeLevelIndex (signedContent μ) a v = x := by
      change contentLevelIndex (signedContent μ) (-a) w.rev.rev = x
      rw [Fin.rev_rev]
      exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hmem⟩)
    let u : Fin (contentLevelIndexSet (signedContent μ) a).card := ⟨v.val, by rw [hpq]; exact v.isLt⟩
    simpa only [hv] using (hpair u v rfl).2

/-- The unique-site obstruction at absolute content one is an interior
parallelogram whenever its genuine raw datum has the translated gap. -/
theorem rawUnitContent_simple_site_parallelogram {n : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ)
    (d : UnitaryBlockDatum (contentLevelIndexSet (signedContent μ) 1).card
      (contentLevelIndexSet (signedContent μ) (-1)).card)
    (hd : d.IsValid) (k : Fin d.length)
    (hlocal : contentLocalTwistedWeight (signedContent μ) 1 μ = d.lowestWeight)
    (x : Fin n) (hx : signedContent μ x = 1 ∨ signedContent μ x = -1)
    (hsimple : (absoluteSites μ).count (site μ x).natAbs = 1)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hhalf : ℓ < 1 / 2)
    (hgap : d.AvoidsGap (ℓ + contentLevelDelta (signedContent μ) 1)
      (h + contentLevelDelta (signedContent μ) 1)) :
    (d.block k).IsParallelogram ∧
      ℓ + contentLevelDelta (signedContent μ) 1 < (d.block k).content ∧
      (d.block k).content < h + contentLevelDelta (signedContent μ) 1 := by
  have ha : (0 : ℝ) < 1 := by norm_num
  have hl : ℓ < 1 := by linarith
  have hh : 1 < h := by have hw := hgap.1; linarith
  have hb := rawContentDatum_balanced_of_interior μ hμ 1 ha d hd hlocal k hl hh hgap
  have hrect : (d.block k).shape ≠ .rectangle := by
    intro hrect
    have hc := rawRectangle_absoluteSite_repeated μ hμ 1 ha d hd k hrect hlocal x hx
    rw [hsimple] at hc
    omega
  have htrap : (d.block k).shape ≠ .trapezoid := by
    intro ht
    have hs := (hd.1 k).2.1
    simp only [ht] at hs
    rcases hs with hs | hs <;> omega
  have hp : (d.block k).IsParallelogram := by
    cases hs : (d.block k).shape with
    | rectangle => exact (hrect hs).elim
    | parallelogramPlus => exact Or.inl hs
    | parallelogramMinus => exact Or.inr hs
    | trapezoid => exact (htrap hs).elim
  refine ⟨hp, ?_, ?_⟩ <;>
    rw [rawContentDatum_content μ hμ 1 ha d hd hlocal k] <;> linarith

end ClassicalFPP.SectionFour
