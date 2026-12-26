import ClassicalFPP.SectionFourCentralZeroFibreLineWeight
import ClassicalFPP.SectionFourPlateauDecomposition

/-! The original zero-content positions inside the central interval. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

/-- After the central weight is put in the displayed orientation, the
original zero-content positions are precisely the `j+b` positions
following the `s` positive central half-content positions. -/
theorem original_central_zero_content_iff {n s j b : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = centralRank μ)
    (hform : ∀ i, centralWeight μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (i : Fin n) :
    signedContent μ i = 0 ↔
      (positiveIndices μ).card + s ≤ i.val ∧
        i.val < (positiveIndices μ).card + s + j + b := by
  let P := (positiveIndices μ).card
  let Q := (negativeIndices μ).card
  have hP : 1 / 2 < signedContent μ i ↔ i.val < P := by
    simpa only [P, positiveIndices] using
      (upperLevel_card_iff (signedContent μ) (signedContent_antitone μ hμ) (1 / 2) i)
  have hQ : signedContent μ i < -1 / 2 ↔ n - Q ≤ i.val := by
    simpa only [Q, negativeIndices] using
      (lowerLevel_card_iff (signedContent μ) (signedContent_antitone μ hμ) (-1 / 2) i)
  have hlen' : 2 * s + j + b = n - P - Q := hlen
  by_cases hiP : i.val < P
  · have hp := hP.mpr hiP
    constructor
    · intro hz; rw [hz] at hp; norm_num at hp
    · intro hi; omega
  by_cases hiQ : n - Q ≤ i.val
  · have hq := hQ.mpr hiQ
    constructor
    · intro hz; rw [hz] at hq; norm_num at hq
    · intro hi; omega
  let k : Fin (centralRank μ) := ⟨i.val - P, by dsimp only [centralRank]; omega⟩
  have hk : centralIndex μ k = i := Fin.ext (by
    change P + (i.val - P) = i.val
    omega)
  have hcontent := centralWeight_signedContent μ hμ k
  rw [hk] at hcontent
  rw [central_normal_signedContent (centralWeight μ) hlen hform] at hcontent
  have hkv : k.val = i.val - P := rfl
  by_cases hfirst : k.val < s
  · rw [if_pos hfirst] at hcontent
    constructor
    · intro hz; rw [hz] at hcontent; norm_num at hcontent
    · intro hi; omega
  · rw [if_neg hfirst] at hcontent
    by_cases hmiddle : k.val < centralRank μ - s
    · rw [if_pos hmiddle] at hcontent
      constructor <;> intro h
      · dsimp only [centralRank] at hmiddle hkv
        omega
      · exact hcontent.symm
    · rw [if_neg hmiddle] at hcontent
      constructor
      · intro hz; rw [hz] at hcontent; norm_num at hcontent
      · intro hi; dsimp only [centralRank] at hmiddle hkv; omega

/-- The original positive and negative contents each contain the
corresponding exterior positions and `s` central positions. -/
theorem original_central_zero_content_counts {n s j b : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = centralRank μ) (hmove : 0 < j + b)
    (hform : ∀ i, centralWeight μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    contentAboveCount (signedContent μ) 0 = (positiveIndices μ).card + s ∧
      contentBelowCount (signedContent μ) 0 = (negativeIndices μ).card + s ∧
      (contentLevelIndexSet (signedContent μ) 0).card = j + b := by
  let P := (positiveIndices μ).card
  let Q := (negativeIndices μ).card
  let c := signedContent μ
  have hlen' : 2 * s + j + b = n - P - Q := hlen
  have hPQ := exterior_counts_le μ
  have hm : Antitone c := signedContent_antitone μ hμ
  let first : Fin n := ⟨P + s, by omega⟩
  have hfirst : c first = 0 :=
    (original_central_zero_content_iff μ hμ hlen hform first).mpr (by
      change P + s ≤ P + s ∧ P + s < P + s + j + b
      omega)
  let last : Fin n := ⟨P + s + j + b - 1, by omega⟩
  have hlast : c last = 0 :=
    (original_central_zero_content_iff μ hμ hlen hform last).mpr (by
      change P + s ≤ P + s + j + b - 1 ∧
        P + s + j + b - 1 < P + s + j + b
      omega)
  have hpos (i : Fin n) : 0 < c i ↔ i.val < P + s := by
    constructor
    · intro hi
      by_contra hn
      have hc := hm (show first ≤ i by change P + s ≤ i.val; omega)
      rw [hfirst] at hc
      linarith
    · intro hi
      have hc := hm (show i ≤ first by change i.val ≤ P + s; omega)
      rw [hfirst] at hc
      have hn : c i ≠ 0 := by
        intro hz
        have hh := (original_central_zero_content_iff μ hμ hlen hform i).mp hz
        omega
      exact lt_of_le_of_ne hc (Ne.symm hn)
  have hneg (i : Fin n) : c i < 0 ↔ P + s + j + b ≤ i.val := by
    constructor
    · intro hi
      by_contra hn
      have hc := hm (show i ≤ last by change i.val ≤ P + s + j + b - 1; omega)
      rw [hlast] at hc
      linarith
    · intro hi
      have hc := hm (show last ≤ i by change P + s + j + b - 1 ≤ i.val; omega)
      rw [hlast] at hc
      have hn : c i ≠ 0 := by
        intro hz
        have hh := (original_central_zero_content_iff μ hμ hlen hform i).mp hz
        omega
      exact lt_of_le_of_ne hc hn
  have hpcount : contentAboveCount c 0 = P + s := by
    have he : (Finset.univ.filter (fun i ↦ 0 < c i)) =
        Finset.univ.filter (fun i : Fin n ↦ i.val < P + s) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpos i
    rw [contentAboveCount, he, Fin.card_filter_val_lt, min_eq_right (by omega)]
  have hncount : contentBelowCount c 0 = Q + s := by
    have he : (Finset.univ.filter (fun i ↦ c i < 0)) =
        Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < P + s + j + b) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact hneg i
    have hsmall : (Finset.univ.filter (fun i : Fin n ↦ i.val < P + s + j + b)).card =
        P + s + j + b := by
      rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ i.val < P + s + j + b)
    rw [hsmall, Finset.card_univ, Fintype.card_fin] at hsum
    rw [contentBelowCount, he]
    omega
  have hzcount : (contentLevelIndexSet c 0).card = j + b := by
    have hpartition := contentLevel_zero_card_partition c
    rw [hpcount, hncount] at hpartition
    omega
  exact ⟨hpcount, hncount, hzcount⟩

/-- The selected zero-content factor of the original weight has the
canonical compact row `(1^j,0^b)`, with its original exterior shift
cancelled. The hypothesis `0<j+b` is supplied by Proposition 4.3 in
the application to a moving line. -/
theorem original_central_zero_fibre_line_weight {n s j b : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = centralRank μ) (hmove : 0 < j + b)
    (hform : ∀ i, centralWeight μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    let r := (contentLevelIndexSet (signedContent μ) 0).card
    r = j + b ∧ ∀ i : Fin r,
      zeroContentFibreWeight μ i = if i.val < j then 1 else 0 := by
  dsimp only
  let P := (positiveIndices μ).card
  let Q := (negativeIndices μ).card
  let c := signedContent μ
  obtain ⟨habove, hbelow, hcard⟩ :=
    original_central_zero_content_counts μ hμ hlen hmove hform
  refine ⟨hcard, fun i ↦ ?_⟩
  have hm : Antitone c := signedContent_antitone μ hμ
  have hposition := antitone_real_level_position c hm 0 i
  rw [habove] at hposition
  let k : Fin (centralRank μ) := ⟨s + i.val, by
    have hi := i.isLt
    omega⟩
  have hind : contentLevelIndex c 0 i = centralIndex μ k := Fin.ext (by
    change (contentLevelIndex c 0 i).val = P + (s + i.val)
    omega)
  have hweight : zeroContentFibreWeight μ i = centralWeight μ k := by
    dsimp only [zeroContentFibreWeight, centralWeight]
    rw [hind, habove, hbelow]
    push_cast
    ring
  rw [hweight, hform]
  change (if s + i.val < s + j then (1 : ℤ)
      else if s + i.val < s + j + b then 0 else -1) =
    if i.val < j then 1 else 0
  have hi := i.isLt
  split_ifs <;> omega

/-- The actual selected zero-content factor has the canonical sign-line
compact weight attached to `j` sign lines and `b` trivial lines. -/
theorem original_central_zero_fibre_canonical_line_weight {n s j b : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = centralRank μ) (hmove : 0 < j + b)
    (hform : ∀ i, centralWeight μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    let r := (contentLevelIndexSet (signedContent μ) 0).card
    j ≤ r ∧ zeroContentFibreWeight μ = centralLineWeight r j := by
  dsimp only
  obtain ⟨hcard, hrow⟩ := original_central_zero_fibre_line_weight μ hμ hlen hmove hform
  constructor
  · omega
  · funext i
    exact (hrow i).trans (by rfl)

end ClassicalFPP.SectionFour
