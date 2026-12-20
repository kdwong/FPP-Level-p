import ClassicalFPP.SectionFourSiteContentRestriction
import ClassicalFPP.SectionFourCoarseParameterShift
import ClassicalFPP.SectionFourLocalReversalSites

/-! The untruncated local site content of the original nonzero signed axes. -/

noncomputable section
open scoped Classical

set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

private theorem site_pos_of_content_pos {n : ℕ} (μ : Fin n → ℤ) (i : Fin n)
    (hi : 0 < signedContent μ i) : 0 < site μ i := by
  by_contra hn
  rw [signedContent_of_nonpos μ i (le_of_not_gt hn)] at hi
  have h : 0 ≤ splitSymplecticContent (absoluteSites μ) (site μ i).natAbs := by
    unfold splitSymplecticContent
    exact le_max_left _ _
  linarith

private theorem site_neg_of_content_neg {n : ℕ} (μ : Fin n → ℤ) (i : Fin n)
    (hi : signedContent μ i < 0) : site μ i < 0 := by
  by_contra hn
  rw [signedContent_of_nonneg μ i (le_of_not_gt hn)] at hi
  have h : 0 ≤ splitSymplecticContent (absoluteSites μ) (site μ i).natAbs := by
    unfold splitSymplecticContent
    exact le_max_left _ _
  linarith

private theorem real_pos_of_sign_one {x : ℝ} (h : Real.sign x = 1) : 0 < x := by
  by_contra hn
  rcases lt_or_eq_of_le (le_of_not_gt hn) with hx | hx
  · rw [Real.sign_of_neg hx] at h
    norm_num at h
  · rw [hx, Real.sign_zero] at h
    norm_num at h

private theorem real_neg_of_sign_neg_one {x : ℝ} (h : Real.sign x = -1) : x < 0 := by
  have hp : 0 < -x := real_pos_of_sign_one (by rw [Real.sign_neg, h]; norm_num)
  linarith

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
local notation "c" => signedContent μ
local notation "s" => signContentGrading c
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card
local notation "z" => (contentLocalComplementSet s 1).card
local notation "Axes" => contentLocalProductAxes s 1 zero_lt_one
local notation "localWeight" => contentLocalTwistedWeight s 1 μ
local notation "sites" => unitaryShiftedSites (localWeight)

private theorem coarse_top_content_pos (i : Fin p) :
    0 < c (contentLevelIndex s 1 i) :=
  real_pos_of_sign_one (contentLevelIndex_level s 1 i)

private theorem coarse_bottom_content_neg (i : Fin q) :
    c (contentNegativeLevelIndex s 1 i) < 0 :=
  real_neg_of_sign_neg_one (contentNegativeLevelIndex_level s 1 i)

include hμ

/-- Restricting to the nonzero signed axes removes precisely the zero
axes and their common exterior offset from the original site content. -/
theorem coarseContent_unitarySiteContent (i : Fin n) (hi : c i ≠ 0) :
    |c i| = max 0 (unitarySiteContent (sites)
      (|(site μ i : ℝ)| + (contentLocalSiteOffset s 1 : ℝ))) := by
  let A : Fin n → ℝ := fun j ↦ |(site μ j : ℝ)|
  let offset : ℝ := -(contentLocalSiteOffset s 1 : ℝ)
  let outside : Multiset ℝ := Finset.univ.val.map
    (fun j : Fin z ↦ A ((Axes).symm (.inr j)))
  let e : (Fin p ⊕ Fin q) ⊕ Fin z ≃ Fin n :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin z))).trans (Axes).symm
  have hs : Antitone s := signContentGrading_antitone c (signedContent_antitone μ hμ)
  have htop (j : Fin p) : A (contentLevelIndex s 1 j) =
      unitaryTopSite (localWeight) j + offset := by
    have hp : 0 < (site μ (contentLevelIndex s 1 j) : ℝ) := by
      exact_mod_cast site_pos_of_content_pos μ _ (coarse_top_content_pos μ j)
    have h := contentLocalTwistedWeight_top_site s hs 1 zero_lt_one μ j
    dsimp [A, offset]
    rw [abs_of_pos hp]
    linarith
  have hbottom (j : Fin q) : A (contentNegativeLevelIndex s 1 j) =
      unitaryBottomSite (localWeight) j + offset := by
    have hn : (site μ (contentNegativeLevelIndex s 1 j) : ℝ) < 0 := by
      exact_mod_cast site_neg_of_content_neg μ _ (coarse_bottom_content_neg μ j)
    have h := contentLocalTwistedWeight_bottom_site s hs 1 zero_lt_one μ j
    dsimp [A, offset]
    rw [abs_of_neg hn]
    linarith
  have hmap : Finset.univ.val.map (fun a ↦ A (e a)) = Finset.univ.val.map A := by
    change Finset.univ.val.map (A ∘ e) = _
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  rw [multiset_map_univ_sum, multiset_map_univ_sum] at hmap
  simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.refl_apply, contentLocalProductAxes_top, contentLocalProductAxes_bottom] at hmap
  have hall : Finset.univ.val.map A = (sites).map (fun x ↦ x + offset) + outside := by
    rw [← hmap]
    simp only [unitaryShiftedSites, Multiset.map_add, Multiset.map_map, Function.comp_def,
      ← htop, ← hbottom]
    rfl
  have hcard : (n : ℝ) = (p : ℝ) + q + outside.card := by
    have h := congrArg Multiset.card hall
    simp only [Multiset.card_map, Multiset.card_add, unitaryShiftedSites] at h
    change (Finset.univ : Finset (Fin n)).card =
      (Finset.univ : Finset (Fin p)).card + (Finset.univ : Finset (Fin q)).card + outside.card at h
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hoffset : offset = (outside.card : ℝ) := by
    dsimp [offset]
    rw [coarse_contentLocalSiteOffset s (signContentGrading_values c)]
    push_cast
    linarith
  have hzero (j : Fin z) : c ((Axes).symm (.inr j)) = 0 := by
    have hc := contentLocalProductAxes_complement s 1 zero_lt_one j
    have hz : s ((Axes).symm (.inr j)) = 0 := by
      rcases signContentGrading_values c ((Axes).symm (.inr j)) with h | h | h
      · exact False.elim (hc (by rw [h]; norm_num))
      · exact h
      · exact False.elim (hc (by rw [h]; norm_num))
    exact Real.sign_eq_zero_iff.mp hz
  have hbelow : ∀ y ∈ outside, y < A i := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hy
    by_contra hn
    have hle : (site μ i).natAbs ≤ (site μ ((Axes).symm (.inr j))).natAbs := by
      have h : ((site μ i).natAbs : ℝ) ≤
          ((site μ ((Axes).symm (.inr j))).natAbs : ℝ) := by
        simpa only [Nat.cast_natAbs, Int.cast_abs] using (le_of_not_gt hn)
      exact_mod_cast h
    have hm := absoluteContent_monotone μ hμ i ((Axes).symm (.inr j)) hle
    rw [← abs_signedContent μ i, ← abs_signedContent μ ((Axes).symm (.inr j)),
      hzero j, abs_zero] at hm
    exact (not_le_of_gt (abs_pos.mpr hi)) hm
  have hraw : unitarySiteContent (Finset.univ.val.map A) (A i) =
      unitarySiteContent (sites) (A i - offset) := by
    have h := unitarySiteContent_earlier_complement (Finset.univ.val.map A)
      (sites) outside offset (A i - offset) hall (by simpa using hbelow)
    rw [sub_add_cancel] at h
    linarith only [h, hoffset]
  have hreal : (absoluteSites μ).map (fun b : ℕ ↦ (b : ℝ)) = Finset.univ.val.map A := by
    simp only [absoluteSites, Multiset.map_map, Function.comp_def, Nat.cast_natAbs, Int.cast_abs]
    rfl
  rw [abs_signedContent, splitSymplecticContent_eq_max_unitarySiteContent, hreal]
  rw [Nat.cast_natAbs, Int.cast_abs]
  change max 0 (unitarySiteContent (Finset.univ.val.map A) (A i)) = _
  rw [hraw]
  simp only [A, offset, sub_neg_eq_add]

/-- The positive original signed content is the positive part of its
local top-row site content. -/
theorem coarseContent_top_unitarySiteContent (i : Fin p) :
    c (contentLevelIndex s 1 i) =
      max 0 (unitarySiteContent (sites) (unitaryTopSite (localWeight) i)) := by
  have hp := coarse_top_content_pos μ i
  have h := coarseContent_unitarySiteContent μ hμ _ (ne_of_gt hp)
  rw [abs_of_pos hp] at h
  have hsite : |(site μ (contentLevelIndex s 1 i) : ℝ)| +
      (contentLocalSiteOffset s 1 : ℝ) = unitaryTopSite (localWeight) i := by
    have hs : 0 < (site μ (contentLevelIndex s 1 i) : ℝ) := by
      exact_mod_cast site_pos_of_content_pos μ _ hp
    rw [abs_of_pos hs]
    exact (contentLocalTwistedWeight_top_site s
      (signContentGrading_antitone c (signedContent_antitone μ hμ)) 1 zero_lt_one μ i).symm
  exact h.trans (congrArg (fun x ↦ max 0 (unitarySiteContent (sites) x)) hsite)

/-- The negative original signed content has the contragredient sign
and is the positive part of its local bottom-row site content. -/
theorem coarseContent_bottom_unitarySiteContent (i : Fin q) :
    -c (contentNegativeLevelIndex s 1 i) =
      max 0 (unitarySiteContent (sites) (unitaryBottomSite (localWeight) i)) := by
  have hn := coarse_bottom_content_neg μ i
  have h := coarseContent_unitarySiteContent μ hμ _ (ne_of_lt hn)
  rw [abs_of_neg hn] at h
  have hsite : |(site μ (contentNegativeLevelIndex s 1 i) : ℝ)| +
      (contentLocalSiteOffset s 1 : ℝ) = unitaryBottomSite (localWeight) i := by
    have hs : (site μ (contentNegativeLevelIndex s 1 i) : ℝ) < 0 := by
      exact_mod_cast site_neg_of_content_neg μ _ hn
    rw [abs_of_neg hs]
    exact (contentLocalTwistedWeight_bottom_site s
      (signContentGrading_antitone c (signedContent_antitone μ hμ)) 1 zero_lt_one μ i).symm
  exact h.trans (congrArg (fun x ↦ max 0 (unitarySiteContent (sites) x)) hsite)

end ClassicalFPP.SectionFour
