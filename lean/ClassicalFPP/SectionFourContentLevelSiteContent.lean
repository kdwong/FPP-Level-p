import ClassicalFPP.SectionFourSiteContentComplement
import ClassicalFPP.SectionFourLocalReversalSites
import ClassicalFPP.SectionFourContentLevelProductAxes

/-! Site contents of an arbitrary chosen positive fibre of an odd monotone grading. -/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

private theorem oddMonotone_zero (F : ℝ → ℝ) (hodd : ∀ x, F (-x) = -F x) : F 0 = 0 := by
  have h := hodd 0
  rw [neg_zero] at h
  linarith

private theorem transformed_pos (F : ℝ → ℝ) (hmono : Monotone F)
    (hodd : ∀ x, F (-x) = -F x) {x : ℝ} (hx : 0 < F x) : 0 < x := by
  by_contra h
  have hm := hmono (le_of_not_gt h)
  rw [oddMonotone_zero F hodd] at hm
  linarith

private theorem site_pos_of_content_pos {n : ℕ} (μ : Fin n → ℤ) (i : Fin n)
    (hi : 0 < signedContent μ i) : 0 < site μ i := by
  by_contra hn
  rw [signedContent_of_nonpos μ i (le_of_not_gt hn)] at hi
  have h : 0 ≤ splitSymplecticContent (absoluteSites μ) (site μ i).natAbs := le_max_left _ _
  linarith

private theorem site_neg_of_content_neg {n : ℕ} (μ : Fin n → ℤ) (i : Fin n)
    (hi : signedContent μ i < 0) : site μ i < 0 := by
  by_contra hn
  rw [signedContent_of_nonneg μ i (le_of_not_gt hn)] at hi
  have h : 0 ≤ splitSymplecticContent (absoluteSites μ) (site μ i).natAbs := le_max_left _ _
  linarith

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x) (a : ℝ) (ha : 0 < a)
local notation "c" => signedContent μ
local notation "s" => F ∘ signedContent μ
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "z" => (contentLocalComplementSet s a).card
local notation "Axes" => contentLocalProductAxes s a ha
local notation "localWeight" => contentLocalTwistedWeight s a μ
local notation "sites" => unitaryShiftedSites (localWeight)
include hμ hmono hodd ha

/-- Removing the other grading fibres subtracts exactly the number of
exterior axes from the untruncated local site content. -/
theorem contentLevel_unitarySiteContent (i : Fin n) (hi : |s i| = a) :
    |c i| = max 0 (unitarySiteContent (sites)
      (|(site μ i : ℝ)| + (contentLocalSiteOffset s a : ℝ)) -
        ((contentAboveCount s a : ℝ) + contentBelowCount s (-a))) := by
  let A : Fin n → ℝ := fun j ↦ |(site μ j : ℝ)|
  let offset : ℝ := -(contentLocalSiteOffset s a : ℝ)
  let outside : Multiset ℝ := Finset.univ.val.map
    (fun j : Fin z ↦ A ((Axes).symm (.inr j)))
  let exteriorGrades : Multiset ℝ := Finset.univ.val.map
    (fun j : Fin z ↦ s ((Axes).symm (.inr j)))
  let e : (Fin p ⊕ Fin q) ⊕ Fin z ≃ Fin n :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin z))).trans (Axes).symm
  have hs : Antitone s := hmono.comp_antitone (signedContent_antitone μ hμ)
  have htop (j : Fin p) : A (contentLevelIndex s a j) =
      unitaryTopSite (localWeight) j + offset := by
    have hc : 0 < c (contentLevelIndex s a j) :=
      transformed_pos F hmono hodd (by change 0 < s _; rw [contentLevelIndex_level s a j]; exact ha)
    have hp : 0 < (site μ (contentLevelIndex s a j) : ℝ) := by
      exact_mod_cast site_pos_of_content_pos μ _ hc
    have h := contentLocalTwistedWeight_top_site s hs a ha μ j
    dsimp [A, offset]
    rw [abs_of_pos hp]
    linarith
  have hbottom (j : Fin q) : A (contentNegativeLevelIndex s a j) =
      unitaryBottomSite (localWeight) j + offset := by
    have hc : c (contentNegativeLevelIndex s a j) < 0 := by
      have hp := transformed_pos F hmono hodd (x := -c (contentNegativeLevelIndex s a j))
        (by rw [hodd]; change 0 < -s _; rw [contentNegativeLevelIndex_level s a j]; linarith)
      linarith
    have hn : (site μ (contentNegativeLevelIndex s a j) : ℝ) < 0 := by
      exact_mod_cast site_neg_of_content_neg μ _ hc
    have h := contentLocalTwistedWeight_bottom_site s hs a ha μ j
    dsimp [A, offset]
    rw [abs_of_neg hn]
    linarith
  have hmap (f : Fin n → ℝ) : Finset.univ.val.map f =
      (Finset.univ.val.map (fun j : Fin p ↦ f (contentLevelIndex s a j)) +
        Finset.univ.val.map (fun j : Fin q ↦ f (contentNegativeLevelIndex s a j))) +
          Finset.univ.val.map (fun j : Fin z ↦ f ((Axes).symm (.inr j))) := by
    have he : Finset.univ.val.map (fun j ↦ f (e j)) = Finset.univ.val.map f := by
      change Finset.univ.val.map (f ∘ e) = _
      rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
    rw [multiset_map_univ_sum, multiset_map_univ_sum] at he
    simpa only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.refl_apply, contentLocalProductAxes_top, contentLocalProductAxes_bottom] using he.symm
  have hall : Finset.univ.val.map A = (sites).map (fun x ↦ x + offset) + outside := by
    rw [hmap A]
    simp only [unitaryShiftedSites, Multiset.map_add, Multiset.map_map]
    change (Finset.univ.val.map (fun j : Fin p ↦ A (contentLevelIndex s a j)) +
      Finset.univ.val.map (fun j : Fin q ↦ A (contentNegativeLevelIndex s a j))) + outside =
      (Finset.univ.val.map (fun j : Fin p ↦ unitaryTopSite (localWeight) j + offset) +
        Finset.univ.val.map (fun j : Fin q ↦ unitaryBottomSite (localWeight) j + offset)) + outside
    rw [show (fun j : Fin p ↦ A (contentLevelIndex s a j)) =
      (fun j ↦ unitaryTopSite (localWeight) j + offset) from funext htop,
      show (fun j : Fin q ↦ A (contentNegativeLevelIndex s a j)) =
      (fun j ↦ unitaryBottomSite (localWeight) j + offset) from funext hbottom]
  have hcard : (n : ℝ) = (p : ℝ) + q + outside.card := by
    have h := congrArg Multiset.card hall
    simp only [Multiset.card_map, Multiset.card_add, unitaryShiftedSites] at h
    change (Finset.univ : Finset (Fin n)).card =
      (Finset.univ : Finset (Fin p)).card + (Finset.univ : Finset (Fin q)).card + outside.card at h
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have habs (j : Fin n) : |s j| = F |c j| := oddMonotone_abs F hmono hodd _
  have hAm {j k : Fin n} (hjk : A j ≤ A k) : |s j| ≤ |s k| := by
    rw [habs, habs]
    apply hmono
    rw [abs_signedContent, abs_signedContent]
    apply absoluteContent_monotone μ hμ
    have hh : ((site μ j).natAbs : ℝ) ≤ ((site μ k).natAbs : ℝ) := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hjk
    exact_mod_cast hh
  have hne (j : Fin z) : |s ((Axes).symm (.inr j))| ≠ a :=
    contentLocalProductAxes_complement s a ha j
  have hneq (j : Fin z) : A ((Axes).symm (.inr j)) ≠ A i := by
    intro he
    apply hne j
    have h1 := hAm he.le
    have h2 := hAm he.symm.le
    rw [hi] at h1 h2
    exact le_antisymm h1 h2
  have hgreater (j : Fin z) : A i < A ((Axes).symm (.inr j)) ↔
      a < |s ((Axes).symm (.inr j))| := by
    constructor
    · intro hj
      have hm := hAm hj.le
      rw [hi] at hm
      exact lt_of_le_of_ne hm (hne j).symm
    · intro hj
      by_contra hn
      have hm := hAm (le_of_not_gt hn)
      rw [hi] at hm
      linarith
  have hnotmem : A i ∉ outside := by
    intro hm
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
    exact hneq j hj
  have hext : (outside.filter (A i < ·)).card =
      contentAboveCount s a + contentBelowCount s (-a) := by
    have htopnil : ((Finset.univ.val.map (fun j : Fin p ↦ s (contentLevelIndex s a j))).filter
        (a < |·|)) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro y hy hylt
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hy
      rw [contentLevelIndex_level s a j, abs_of_pos ha] at hylt
      exact (lt_irrefl a) hylt
    have hbottomnil : ((Finset.univ.val.map (fun j : Fin q ↦ s (contentNegativeLevelIndex s a j))).filter
        (a < |·|)) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro y hy hylt
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hy
      rw [contentNegativeLevelIndex_level s a j, abs_neg, abs_of_pos ha] at hylt
      exact (lt_irrefl a) hylt
    have hg : ((Finset.univ.val.map s).filter (a < |·|)).card =
        (exteriorGrades.filter (a < |·|)).card := by
      rw [hmap s, Multiset.filter_add, Multiset.filter_add, htopnil, hbottomnil,
        zero_add, zero_add]
    rw [← contentLevel_exterior_card s a ha, hg]
    simp only [outside, exteriorGrades, Multiset.filter_map, Function.comp_def, Multiset.card_map]
    congr 1
    apply Multiset.filter_congr
    intro j _
    exact hgreater j
  have hsplit : (outside.filter (· < A i)).card + (outside.filter (A i < ·)).card =
      outside.card := by
    have h := congrArg Multiset.card (Multiset.filter_add_not (fun x ↦ x < A i) outside)
    rw [Multiset.card_add] at h
    convert h using 1
    congr 2
    apply Multiset.filter_congr
    intro x hx
    have hn : x ≠ A i := fun hh ↦ hnotmem (hh ▸ hx)
    exact ⟨fun hh ↦ not_lt.mpr hh.le, fun hh ↦ lt_of_le_of_ne (le_of_not_gt hh) hn.symm⟩
  have hoffset : offset - ((outside.filter (· < A i)).card : ℝ) =
      -((contentAboveCount s a : ℝ) + contentBelowCount s (-a)) := by
    have hh : ((outside.filter (· < A i)).card : ℝ) + contentAboveCount s a +
        contentBelowCount s (-a) = outside.card := by
      have hh := hsplit
      rw [hext] at hh
      rw [← Nat.add_assoc] at hh
      exact_mod_cast hh
    dsimp [offset]
    simp only [contentLocalSiteOffset, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast]
    linarith
  have hraw : unitarySiteContent (Finset.univ.val.map A) (A i) =
      unitarySiteContent (sites) (A i - offset) -
        ((contentAboveCount s a : ℝ) + contentBelowCount s (-a)) := by
    have h := unitarySiteContent_complement (Finset.univ.val.map A) (sites) outside
      offset (A i - offset) hall (by simpa using hnotmem)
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

/-- The top-row site content differs from the original content only
by the number of exterior axes. -/
theorem contentLevel_top_unitarySiteContent (i : Fin p) :
    c (contentLevelIndex s a i) = max 0
      (unitarySiteContent (sites) (unitaryTopSite (localWeight) i) -
        ((contentAboveCount s a : ℝ) + contentBelowCount s (-a))) := by
  have hp : 0 < c (contentLevelIndex s a i) :=
    transformed_pos F hmono hodd (by change 0 < s _; rw [contentLevelIndex_level s a i]; exact ha)
  have h := contentLevel_unitarySiteContent μ hμ F hmono hodd a ha
    (contentLevelIndex s a i) (by rw [contentLevelIndex_level s a i, abs_of_pos ha])
  rw [abs_of_pos hp] at h
  have hsite : |(site μ (contentLevelIndex s a i) : ℝ)| +
      (contentLocalSiteOffset s a : ℝ) = unitaryTopSite (localWeight) i := by
    have hs : 0 < (site μ (contentLevelIndex s a i) : ℝ) := by
      exact_mod_cast site_pos_of_content_pos μ _ hp
    rw [abs_of_pos hs]
    exact (contentLocalTwistedWeight_top_site s
      (hmono.comp_antitone (signedContent_antitone μ hμ)) a ha μ i).symm
  exact h.trans (congrArg (fun x ↦ max 0 (unitarySiteContent (sites) x -
    ((contentAboveCount s a : ℝ) + contentBelowCount s (-a)))) hsite)

/-- The bottom row has the contragredient sign and the same exterior correction. -/
theorem contentLevel_bottom_unitarySiteContent (i : Fin q) :
    -c (contentNegativeLevelIndex s a i) = max 0
      (unitarySiteContent (sites) (unitaryBottomSite (localWeight) i) -
        ((contentAboveCount s a : ℝ) + contentBelowCount s (-a))) := by
  have hn : c (contentNegativeLevelIndex s a i) < 0 := by
    have hp := transformed_pos F hmono hodd (x := -c (contentNegativeLevelIndex s a i))
      (by rw [hodd]; change 0 < -s _; rw [contentNegativeLevelIndex_level s a i]; linarith)
    linarith
  have h := contentLevel_unitarySiteContent μ hμ F hmono hodd a ha
    (contentNegativeLevelIndex s a i)
    (by rw [contentNegativeLevelIndex_level s a i, abs_neg, abs_of_pos ha])
  rw [abs_of_neg hn] at h
  have hsite : |(site μ (contentNegativeLevelIndex s a i) : ℝ)| +
      (contentLocalSiteOffset s a : ℝ) = unitaryBottomSite (localWeight) i := by
    have hs : (site μ (contentNegativeLevelIndex s a i) : ℝ) < 0 := by
      exact_mod_cast site_neg_of_content_neg μ _ hn
    rw [abs_of_neg hs]
    exact (contentLocalTwistedWeight_bottom_site s
      (hmono.comp_antitone (signedContent_antitone μ hμ)) a ha μ i).symm
  exact h.trans (congrArg (fun x ↦ max 0 (unitarySiteContent (sites) x -
    ((contentAboveCount s a : ℝ) + contentBelowCount s (-a)))) hsite)

end ClassicalFPP.SectionFour
