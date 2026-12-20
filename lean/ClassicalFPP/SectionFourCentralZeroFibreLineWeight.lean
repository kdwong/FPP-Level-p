import ClassicalFPP.SectionFourCentralPartition
import ClassicalFPP.SectionFourZeroFibreCompactParameter
import ClassicalFPP.SectionFourCentralPrincipalSeries

/-! The zero-content compact weight of a central normal form. -/

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- The positive, negative, and zero content fibres of a central normal
form have respective ranks `s`, `s`, and `j+b`. -/
theorem central_normal_zero_fibre_counts {n s j b : ℕ} (μ : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    contentAboveCount (signedContent μ) 0 = s ∧
      contentBelowCount (signedContent μ) 0 = s ∧
      (contentLevelIndexSet (signedContent μ) 0).card = j + b := by
  obtain ⟨hp, hn, hz⟩ := central_normal_content_counts μ hlen hform
  have hpos : (Finset.univ.filter (fun i ↦ 0 < signedContent μ i)).card = s := by
    convert hp using 1
    congr 1
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, central_normal_signedContent μ hlen hform]
    split_ifs <;> norm_num
  have hneg : (Finset.univ.filter (fun i ↦ signedContent μ i < 0)).card = s := by
    convert hn using 1
    congr 1
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, central_normal_signedContent μ hlen hform]
    split_ifs <;> norm_num
  exact ⟨hpos, hneg, hz⟩

/-- On the zero-content factor of this central weight, the ordered compact row is
`(1^j,0^b)`. Its indices are the original positions `s+i`. -/
theorem central_normal_zero_fibre_line_weight {n s j b : ℕ} (μ : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    let c := signedContent μ
    (contentLevelIndexSet c 0).card = j + b ∧
      ∀ i : Fin (contentLevelIndexSet c 0).card,
        (contentLevelIndex c 0 i).val = s + i.val ∧
          zeroContentFibreWeight μ i = if i.val < j then 1 else 0 := by
  dsimp only
  obtain ⟨habove, hbelow, hcard⟩ := central_normal_zero_fibre_counts μ hlen hform
  refine ⟨hcard, fun i ↦ ?_⟩
  have hm : Antitone (signedContent μ) := by
    apply signedContent_antitone μ
    intro a b hab
    rw [hform a, hform b]
    change a.val ≤ b.val at hab
    split_ifs <;> omega
  have hposition := antitone_real_level_position (signedContent μ) hm 0 i
  rw [habove] at hposition
  refine ⟨hposition, ?_⟩
  have hi := i.isLt
  dsimp only [zeroContentFibreWeight]
  rw [habove, hbelow]
  rw [hform]
  simp only [hposition]
  split_ifs <;> omega

/-- The compact row of the zero-content factor of this central weight is the canonical
sign-line row with exactly `j` positive entries. -/
theorem central_normal_zero_fibre_canonical_line_weight {n s j b : ℕ}
    (μ : Fin n → ℤ) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    let r := (contentLevelIndexSet (signedContent μ) 0).card
    j ≤ r ∧ zeroContentFibreWeight μ = centralLineWeight r j := by
  dsimp only
  obtain ⟨hcard, hrow⟩ := central_normal_zero_fibre_line_weight μ hlen hform
  constructor
  · omega
  · funext i
    exact (hrow i).2.trans (by rfl)

end ClassicalFPP.SectionFour
