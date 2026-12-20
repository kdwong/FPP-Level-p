import ClassicalFPP.SectionFourZeroFibreCompactParameter

/-! The complete signed-axis order on the original zero-content factor. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private theorem positiveVector_sum_ne_zero {r : ℕ} (ν : Fin r → ℤ)
    (hν : Antitone ν) (i j : Fin r) :
    originalLowestPositiveVector ν i + originalLowestPositiveVector ν j ≠ 0 := by
  intro h
  have he : originalLowestPositiveVector ν i = -originalLowestPositiveVector ν j := by
    linarith
  have hc : nativeSignedDiagonal (fun k ↦ (originalLowestPositiveVector ν k : ℂ)) (.inl i) =
      nativeSignedDiagonal (fun k ↦ (originalLowestPositiveVector ν k : ℂ)) (.inr j) := by
    change (originalLowestPositiveVector ν i : ℂ) = -(originalLowestPositiveVector ν j : ℂ)
    exact_mod_cast he
  have hi := originalLowestPositiveVector_signed_injective ν hν hc
  cases hi

private theorem negative_iff_of_positive_iff (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 0 < a ↔ 0 < b) : a < 0 ↔ b < 0 := by
  constructor
  · intro hn
    by_contra hp
    have hbpos : 0 < b := by
      have hble : 0 ≤ b := le_of_not_gt hp
      rcases hble.eq_or_lt with he | he
      · exact False.elim (hb he.symm)
      · exact he
    have := h.mpr hbpos
    linarith
  · intro hn
    by_contra hp
    have hapos : 0 < a := by
      have hale : 0 ≤ a := le_of_not_gt hp
      rcases hale.eq_or_lt with he | he
      · exact False.elim (ha he.symm)
      · exact he
    have := h.mp hapos
    linarith

/-- The local and inherited positive elements give precisely the same
strict order on every pair of signed zero-fibre axes. -/
theorem zeroContentFibreWeight_signed_order_iff {n : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ)
    (p q : Fin (contentLevelIndexSet (signedContent μ) 0).card ⊕
      Fin (contentLevelIndexSet (signedContent μ) 0).card) :
    signedRealDiagonal (originalLowestPositiveVector (zeroContentFibreWeight μ)) p <
      signedRealDiagonal (originalLowestPositiveVector (zeroContentFibreWeight μ)) q ↔
    signedRealDiagonal (originalLowestPositiveVector μ)
      (Sum.map (contentLevelIndex (signedContent μ) 0) (contentLevelIndex (signedContent μ) 0) p) <
    signedRealDiagonal (originalLowestPositiveVector μ)
      (Sum.map (contentLevelIndex (signedContent μ) 0) (contentLevelIndex (signedContent μ) 0) q) := by
  cases p with
  | inl i =>
    cases q with
    | inl j =>
      exact zeroContentFibreWeight_positive_order_iff μ hμ i j
    | inr j =>
      have hneg := negative_iff_of_positive_iff _ _
        (positiveVector_sum_ne_zero _ (zeroContentFibreWeight_antitone μ hμ) i j)
        (positiveVector_sum_ne_zero μ hμ _ _)
        (zeroContentFibreWeight_positive_sum_iff μ hμ i j)
      change originalLowestPositiveVector (zeroContentFibreWeight μ) i <
          -originalLowestPositiveVector (zeroContentFibreWeight μ) j ↔
        originalLowestPositiveVector μ (contentLevelIndex (signedContent μ) 0 i) <
          -originalLowestPositiveVector μ (contentLevelIndex (signedContent μ) 0 j)
      constructor
      · intro h
        have := hneg.mp (by linarith)
        linarith
      · intro h
        have := hneg.mpr (by linarith)
        linarith
  | inr i =>
    cases q with
    | inl j =>
      have hpos := zeroContentFibreWeight_positive_sum_iff μ hμ i j
      change -originalLowestPositiveVector (zeroContentFibreWeight μ) i <
          originalLowestPositiveVector (zeroContentFibreWeight μ) j ↔
        -originalLowestPositiveVector μ (contentLevelIndex (signedContent μ) 0 i) <
          originalLowestPositiveVector μ (contentLevelIndex (signedContent μ) 0 j)
      constructor
      · intro h
        have := hpos.mp (by linarith)
        linarith
      · intro h
        have := hpos.mpr (by linarith)
        linarith
    | inr j =>
      simpa only [signedRealDiagonal, Sum.map_inr, Sum.elim_inr, neg_lt_neg_iff] using
        zeroContentFibreWeight_positive_order_iff μ hμ j i

end ClassicalFPP.SectionFour
