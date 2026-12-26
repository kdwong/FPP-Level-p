import ClassicalFPP.SectionFourCentralDuality
import ClassicalFPP.SectionFourZeroFibreCompactParameter

/-! Duality of the ordered zero-content compact row. -/

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

theorem dualWeight_contentAboveCount {n : ℕ} (μ : Fin n → ℤ) :
    contentAboveCount (signedContent (dualWeight μ)) 0 =
      contentBelowCount (signedContent μ) 0 := by
  classical
  have he : (Finset.univ.filter (fun i : Fin n ↦ 0 < signedContent (dualWeight μ) i)) =
      (Finset.univ.filter (fun i : Fin n ↦ signedContent μ i < 0)).image Fin.rev := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      refine ⟨i.rev, ?_, Fin.rev_rev i⟩
      rw [dualWeight_signedContent] at hi
      linarith
    · rintro ⟨j, hj, rfl⟩
      rw [dualWeight_signedContent, Fin.rev_rev]
      linarith
  unfold contentAboveCount contentBelowCount
  rw [he, Finset.card_image_iff.mpr Fin.rev_injective.injOn]

theorem dualWeight_contentBelowCount {n : ℕ} (μ : Fin n → ℤ) :
    contentBelowCount (signedContent (dualWeight μ)) 0 =
      contentAboveCount (signedContent μ) 0 := by
  classical
  have he : (Finset.univ.filter (fun i : Fin n ↦ signedContent (dualWeight μ) i < 0)) =
      (Finset.univ.filter (fun i : Fin n ↦ 0 < signedContent μ i)).image Fin.rev := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      refine ⟨i.rev, ?_, Fin.rev_rev i⟩
      rw [dualWeight_signedContent] at hi
      linarith
    · rintro ⟨j, hj, rfl⟩
      rw [dualWeight_signedContent, Fin.rev_rev]
      linarith
  unfold contentAboveCount contentBelowCount
  rw [he, Finset.card_image_iff.mpr Fin.rev_injective.injOn]

theorem dualWeight_zeroContentRank {n : ℕ} (μ : Fin n → ℤ) :
    (contentLevelIndexSet (signedContent (dualWeight μ)) 0).card =
      (contentLevelIndexSet (signedContent μ) 0).card := by
  have hd := contentLevel_zero_card_partition (signedContent (dualWeight μ))
  have ho := contentLevel_zero_card_partition (signedContent μ)
  rw [dualWeight_contentAboveCount, dualWeight_contentBelowCount] at hd
  omega

/-- Reversal and negation commute with passage to the actual ordered
zero-content compact row. -/
theorem dualWeight_zeroContentFibreWeight {n : ℕ} (μ : Fin n → ℤ)
    (hμ : Antitone μ)
    (i : Fin (contentLevelIndexSet (signedContent (dualWeight μ)) 0).card) :
    zeroContentFibreWeight (dualWeight μ) i =
      -zeroContentFibreWeight μ (Fin.cast (dualWeight_zeroContentRank μ) i.rev) := by
  have hr := dualWeight_zeroContentRank μ
  have ha := dualWeight_contentAboveCount μ
  have hb := dualWeight_contentBelowCount μ
  have hc := contentLevel_zero_card_partition (signedContent μ)
  have hd := antitone_real_level_position (signedContent (dualWeight μ))
    (signedContent_antitone (dualWeight μ) (dualWeight_antitone μ hμ)) 0 i
  have ho := antitone_real_level_position (signedContent μ)
    (signedContent_antitone μ hμ) 0 (Fin.cast hr i.rev)
  have hi : (contentLevelIndex (signedContent (dualWeight μ)) 0 i).rev =
      contentLevelIndex (signedContent μ) 0 (Fin.cast hr i.rev) := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_cast] at ho ⊢
    omega
  change -μ (contentLevelIndex (signedContent (dualWeight μ)) 0 i).rev -
      ((contentAboveCount (signedContent (dualWeight μ)) 0 : ℤ) -
        contentBelowCount (signedContent (dualWeight μ)) 0) =
    -(μ (contentLevelIndex (signedContent μ) 0 (Fin.cast hr i.rev)) -
      ((contentAboveCount (signedContent μ) 0 : ℤ) -
        contentBelowCount (signedContent μ) 0))
  rw [hi, ha, hb]
  ring

end ClassicalFPP.SectionFour
