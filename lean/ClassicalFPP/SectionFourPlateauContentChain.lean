import ClassicalFPP.SectionFourPlateauLevi
import ClassicalFPP.SectionFourContentChainGrading
import ClassicalFPP.SectionFourTransfer

/-! The nonzero plateau contents belong to the chain starting at a content at most one. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n p : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (hp : IsUpperPlateau μ p)

local notation "f" => (fun j : Fin p ↦ signedContent μ (plateauIndex μ (hp).1 j))
local notation "c" => signedContent μ

include hμ in
private theorem plateau_signedContent_pos (j : Fin p) : 0 < f j := by
  have hP := (upperLevel_card_iff c (signedContent_antitone μ hμ) (1 / 2)
    (plateauIndex μ hp.1 j)).mpr (by
      change (positiveIndices μ).card - (j.val + 1) < (positiveIndices μ).card
      have := hp.1
      have := j.isLt
      omega)
  linarith

include hp in
private theorem plateau_signedContent_site (j : Fin p) :
    f j = splitSymplecticContent (absoluteSites μ) (centralRank μ + 2 * (j.val + 1)) := by
  change signedContent μ (plateauIndex μ hp.1 j) = _
  rw [signedContent_of_nonneg μ _ (by rw [plateau_site_value μ hp]; positivity),
    plateau_absSite_value μ hp]

include hμ in
theorem plateau_first_content_le_one (hp₀ : 0 < p) : f ⟨0, hp₀⟩ ≤ 1 := by
  rw [plateau_signedContent_site μ hp]
  change splitSymplecticContent (absoluteSites μ) (centralRank μ + 2) ≤ 1
  have he : (centralSites μ).filter (· < centralRank μ + 2) = centralSites μ :=
    Multiset.filter_eq_self.mpr fun b hb ↦ (centralSites_bound μ hμ hb).trans_lt (by omega)
  have hc : centralRank μ ≤ ((absoluteSites μ).filter (· < centralRank μ + 2)).card := by
    calc
      centralRank μ = (centralSites μ).card := (centralSites_card μ).symm
      _ ≤ _ := by
        rw [absoluteSites_plateau_decomposition μ hμ hp]
        simp only [Multiset.filter_add, Multiset.card_add, he]
        omega
  unfold splitSymplecticContent
  apply max_le (by norm_num)
  push_cast [Nat.cast_add]
  have hc' : (centralRank μ : ℝ) ≤ (((absoluteSites μ).filter (· < centralRank μ + 2)).card : ℝ) := by
    exact_mod_cast hc
  linarith [Nat.cast_nonneg (α := ℝ) ((absoluteSites μ).count (centralRank μ + 2) - 1)]

include hμ hp in
/-- The positive sites of the plateau lie in one positive content chain
with an initial value at most one. -/
theorem plateau_positive_content_chain (hp₀ : 0 < p) (j : Fin p) :
    contentChainGrading c (f j) = contentChainGrading c (f ⟨0, hp₀⟩) := by
  have hstep (i : ℕ) (hi : i + 1 < p) :
      contentChainGrading c (f ⟨i + 1, hi⟩) =
        contentChainGrading c (f ⟨i, by omega⟩) := by
    let j₀ : Fin p := ⟨i, by omega⟩
    let j₁ : Fin p := ⟨i + 1, hi⟩
    have hpos := plateau_signedContent_pos μ hμ hp j₀
    have hmem : f j₀ ∈ positiveContentValues c := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨plateauIndex μ hp.1 j₀,
        Finset.mem_univ _, abs_of_pos hpos⟩, hpos⟩
    have hmono : f j₀ ≤ f j₁ :=
      signedContent_antitone μ hμ (show plateauIndex μ hp.1 j₁ ≤ plateauIndex μ hp.1 j₀ by
        change (positiveIndices μ).card - (i + 1 + 1) ≤ (positiveIndices μ).card - (i + 1)
        omega)
    have hb : f j₁ - f j₀ ≤ 1 := by
      have he : centralRank μ + 2 * (j₀.val + 1) ∈ absoluteSites μ := by
        rw [← plateau_absSite_value μ hp j₀]
        exact site_mem_absoluteSites μ (plateauIndex μ hp.1 j₀)
      have h := splitSymplecticContent_row_gap (absoluteSites μ)
        (b := centralRank μ + 2 * (j₁.val + 1)) he (by dsimp only [j₀, j₁]; omega)
      rw [plateau_signedContent_site μ hp, plateau_signedContent_site μ hp]
      push_cast at h
      dsimp only [j₀, j₁] at h
      push_cast at h
      linarith
    exact (contentChainStep_eq_of_close (positiveContentValues c)
      (fun _ h ↦ (Finset.mem_filter.mp h).2) hmem hmono hb).symm
  have hall (i : ℕ) (hi : i < p) :
      contentChainGrading c (f ⟨i, hi⟩) = contentChainGrading c (f ⟨0, hp₀⟩) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hstep i hi).trans (ih (by omega))
  exact hall j.val j.isLt

include hμ hp in
/-- Each nonzero retained negative content is the same in absolute value
as the content of its positive plateau partner. -/
theorem plateau_negative_content_of_partner (i : Fin (retainedNegativeCount μ p)) :
    let j : Fin p := ⟨pairPosition μ p i - 1, by
      obtain ⟨h₁, h₂, _⟩ := pairPosition_bounds μ hμ p i
      omega⟩
    |c (negativeIndex μ (retainedNegativeIndex μ p i))| = f j := by
  intro j
  have hs := negativeIndex_site_neg μ hμ (retainedNegativeIndex μ p i)
  have hc := plateau_pair_contents μ hμ hp i
  have hj : j.val + 1 = pairPosition μ p i := by
    have := (pairPosition_bounds μ hμ p i).1
    dsimp only [j]
    omega
  rw [signedContent_of_nonpos μ _ hs.le,
    abs_neg, abs_of_nonneg (le_max_left _ _), plateau_signedContent_site μ hp, hj]
  exact hc.2.trans hc.1.symm

include hμ hp in
/-- Every retained axis belongs to a chain with an absolute content at
most one, as required by the spectral bound of Proposition 4.3. -/
theorem plateau_retained_content_chain_anchor (i : Fin n)
    (hi : (site μ i).natAbs ≤ centralRank μ + 2 * p + 1) :
    ∃ j : Fin n,
      |contentChainGrading c (c j)| = |contentChainGrading c (c i)| ∧ |c j| ≤ 1 := by
  have hPQ := exterior_counts_le μ
  have hp₁ := hp.1
  obtain ⟨hfirst, hlast⟩ := (plateau_absSite_le_iff_interval μ hμ hp i).mp hi
  have abs_grade (x : ℝ) : |contentChainGrading c x| = contentChainGrading c |x| := by
    by_cases hx : 0 ≤ x
    · have hF : 0 ≤ contentChainGrading c x := by
        simpa only [contentChainGrading_zero] using contentChainGrading_monotone c hx
      rw [abs_of_nonneg hF, abs_of_nonneg hx]
    · have hx' := le_of_not_ge hx
      have hF : contentChainGrading c x ≤ 0 := by
        simpa only [contentChainGrading_zero] using contentChainGrading_monotone c hx'
      rw [abs_of_nonpos hF, abs_of_nonpos hx', contentChainGrading_odd]
  have positive_anchor (u : Fin p) (hu : f u = |c i|) : ∃ j : Fin n,
      |contentChainGrading c (c j)| = |contentChainGrading c (c i)| ∧ |c j| ≤ 1 := by
    have hp₀ : 0 < p := lt_of_le_of_lt (Nat.zero_le _) u.isLt
    let j : Fin n := plateauIndex μ hp.1 ⟨0, hp₀⟩
    have hj : 0 < c j := plateau_signedContent_pos μ hμ hp ⟨0, hp₀⟩
    refine ⟨j, ?_, (abs_of_pos hj).trans_le (plateau_first_content_le_one μ hμ hp hp₀)⟩
    rw [abs_grade, abs_grade, abs_of_pos hj, ← hu]
    exact (plateau_positive_content_chain μ hμ hp hp₀ u).symm
  by_cases hpos : i.val < (positiveIndices μ).card
  · let u : Fin p := ⟨(positiveIndices μ).card - i.val - 1, by omega⟩
    have he : plateauIndex μ hp.1 u = i := Fin.ext (by dsimp [plateauIndex, u]; omega)
    exact positive_anchor u ((congrArg c he).trans (abs_of_pos (he ▸
      plateau_signedContent_pos μ hμ hp u)).symm)
  · by_cases hneg : i.val < n - (negativeIndices μ).card
    · have hc := (centralIndices_iff_interval μ hμ i).mpr ⟨by omega, hneg⟩
      exact ⟨i, rfl, (Finset.mem_filter.mp hc).2.trans (by norm_num)⟩
    · let u : Fin (retainedNegativeCount μ p) := ⟨i.val - (n - (negativeIndices μ).card), by omega⟩
      have he : negativeIndex μ (retainedNegativeIndex μ p u) = i := Fin.ext (by
        dsimp [negativeIndex, retainedNegativeIndex, u]
        omega)
      let v : Fin p := ⟨pairPosition μ p u - 1, by
        obtain ⟨h₁, h₂, _⟩ := pairPosition_bounds μ hμ p u
        omega⟩
      have hh : |c (negativeIndex μ (retainedNegativeIndex μ p u))| = f v :=
        plateau_negative_content_of_partner μ hμ hp u
      exact positive_anchor v (hh.symm.trans (congrArg (fun x ↦ |c x|) he))


end ClassicalFPP.SectionFour
