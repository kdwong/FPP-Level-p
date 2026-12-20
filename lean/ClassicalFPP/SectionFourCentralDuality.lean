import ClassicalFPP.SectionFourCentralContents

/-! Duality of the central interval of a symplectic compact weight. -/

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

theorem dualWeight_antitone {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) :
    Antitone (dualWeight μ) := by
  intro i j hij
  dsimp only [dualWeight]
  exact neg_le_neg (hμ (Fin.rev_le_rev.mpr hij))

theorem dualWeight_positive_count {n : ℕ} (μ : Fin n → ℤ) :
    (positiveIndices (dualWeight μ)).card = (negativeIndices μ).card := by
  classical
  have he : positiveIndices (dualWeight μ) = (negativeIndices μ).image Fin.rev := by
    ext i
    simp only [positiveIndices, negativeIndices, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image]
    constructor
    · intro hi
      refine ⟨i.rev, ?_, Fin.rev_rev i⟩
      rw [dualWeight_signedContent] at hi
      have hj : signedContent μ i.rev < -1 / 2 := by linarith
      simpa only [Fin.rev_rev] using hj
    · rintro ⟨j, hj, rfl⟩
      rw [dualWeight_signedContent, Fin.rev_rev]
      linarith
  rw [he, Finset.card_image_iff.mpr]
  exact Fin.rev_injective.injOn

theorem dualWeight_negative_count {n : ℕ} (μ : Fin n → ℤ) :
    (negativeIndices (dualWeight μ)).card = (positiveIndices μ).card := by
  classical
  have he : negativeIndices (dualWeight μ) = (positiveIndices μ).image Fin.rev := by
    ext i
    simp only [positiveIndices, negativeIndices, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image]
    constructor
    · intro hi
      refine ⟨i.rev, ?_, Fin.rev_rev i⟩
      rw [dualWeight_signedContent] at hi
      simpa only [Fin.rev_rev] using (show (1 / 2 : ℝ) < signedContent μ i.rev by linarith)
    · rintro ⟨j, hj, rfl⟩
      rw [dualWeight_signedContent, Fin.rev_rev]
      linarith
  rw [he, Finset.card_image_iff.mpr]
  exact Fin.rev_injective.injOn

theorem dualWeight_centralRank {n : ℕ} (μ : Fin n → ℤ) :
    centralRank (dualWeight μ) = centralRank μ := by
  unfold centralRank
  rw [dualWeight_positive_count, dualWeight_negative_count]
  have h := exterior_counts_le μ
  omega

/-- Central restriction commutes with reversal and negation of the compact
weight, including the translation by the exterior counts. -/
theorem dualWeight_centralWeight {n : ℕ} (μ : Fin n → ℤ)
    (i : Fin (centralRank (dualWeight μ))) :
    centralWeight (dualWeight μ) i =
      -centralWeight μ (Fin.cast (dualWeight_centralRank μ) i.rev) := by
  have hp := dualWeight_positive_count μ
  have hq := dualWeight_negative_count μ
  have hr := dualWeight_centralRank μ
  have h := exterior_counts_le μ
  have hi : (centralIndex (dualWeight μ) i).rev =
      centralIndex μ (Fin.cast hr i.rev) := by
    apply Fin.ext
    simp only [Fin.val_rev, centralIndex, Fin.val_cast]
    dsimp only [centralRank] at hr ⊢
    omega
  change -μ (centralIndex (dualWeight μ) i).rev -
      ((positiveIndices (dualWeight μ)).card - (negativeIndices (dualWeight μ)).card : ℤ) =
    -(μ (centralIndex μ (Fin.cast hr i.rev)) -
      ((positiveIndices μ).card - (negativeIndices μ).card : ℤ))
  rw [hi, hp, hq]
  ring

theorem centralWeight_dualWeight {n : ℕ} (μ : Fin n → ℤ)
    (i : Fin (centralRank (dualWeight μ))) :
    centralWeight (dualWeight μ) i =
      dualWeight (centralWeight μ) (Fin.cast (dualWeight_centralRank μ) i) := by
  rw [dualWeight_centralWeight]
  congr 1
  apply congrArg (centralWeight μ)
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_rev]
  exact congrArg (fun r : ℕ ↦ r - (i.val + 1)) (dualWeight_centralRank μ)

/-- The second orientation of Lemma 4.4 becomes the first orientation
after duality of the original weight, with the same values of `s`, `j`,
and `b`. -/
theorem dualWeight_original_central_normal_form {n s j b : ℕ}
    (μ : Fin n → ℤ)
    (hform : ∀ i, dualWeight (centralWeight μ) i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    ∀ i : Fin (centralRank (dualWeight μ)),
      centralWeight (dualWeight μ) i =
        if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
  intro i
  rw [centralWeight_dualWeight]
  simpa only [Fin.val_cast] using hform (Fin.cast (dualWeight_centralRank μ) i)

end ClassicalFPP.SectionFour
