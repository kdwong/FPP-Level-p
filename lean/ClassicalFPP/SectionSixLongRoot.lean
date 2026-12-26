import ClassicalFPP.SectionSixTerminal

/-! A gap at a signed difference of two orthogonal coordinates. -/

noncomputable section
set_option autoImplicit false
namespace ClassicalFPP.SectionSix.IntegralDatum

/-- For a long simple root, neither sign of a third coordinate can
lie strictly between its endpoints. If the endpoints straddle zero,
short roots must be absent. -/
theorem violation_of_long {ι : Type*} {d : ℕ} {v : ι → ℝ} {i j : ι} (hij : i ≠ j)
    {a b : ℝ} (hi : |a| = |v i|) (hj : |b| = |v j|) (hw : 1 < a - b)
    (avoid : ∀ k, k ≠ i → k ≠ j → ∀ y : ℝ, |y| = |v k| → y ≤ b ∨ a ≤ y)
    (heven : b < 0 → 0 < a → d % 2 = 0) :
    Violation d v := by
  rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_pos (show 0 < a by linarith)] at hi
    rw [abs_of_nonneg hb] at hj
    refine Or.inl ⟨b, a, hb, by linarith, ⟨i, hi.symm⟩, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hki : k = i
    · exact Or.inr (by rw [hki, hi])
    by_cases hkj : k = j
    · exact Or.inl (by rw [hkj, hj])
    exact avoid k hki hkj _ (abs_abs _)
  rcases le_or_gt a 0 with ha | ha
  · rw [abs_of_nonpos ha] at hi
    rw [abs_of_neg hb] at hj
    refine Or.inl ⟨-a, -b, neg_nonneg.mpr ha, by linarith, ⟨j, hj.symm⟩, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hki : k = i
    · exact Or.inl (by rw [hki, hi])
    by_cases hkj : k = j
    · exact Or.inr (by rw [hkj, hj])
    rcases avoid k hki hkj (-|v k|) (by rw [abs_neg, abs_abs]) with h | h
    · right; linarith
    · left; linarith
  rw [abs_of_pos ha] at hi
  rw [abs_of_neg hb] at hj
  have leftBound (k) (hkj : k ≠ j) : a ≤ |v k| := by
    by_cases hki : k = i
    · rw [hki, hi]
    exact (avoid k hki hkj _ (abs_abs _)).resolve_left (hb.trans_le (abs_nonneg _)).not_ge
  have rightBound (k) (hki : k ≠ i) : -b ≤ |v k| := by
    by_cases hkj : k = j
    · rw [hkj, hj]
    rcases avoid k hki hkj (-|v k|) (by rw [abs_neg, abs_abs]) with h | h
    · linarith
    linarith [abs_nonneg (v k)]
  refine Or.inr (Or.inr ⟨heven hb ha, ?_, ?_⟩)
  · intro k
    apply abs_pos.mp
    by_cases hki : k = i
    · exact ha.trans_le (leftBound k (hki ▸ hij))
    exact (neg_pos.mpr hb).trans_le (rightBound k hki)
  intro k l hkl
  by_cases hkj : k = j
  · have hl := leftBound l (by rw [← hkj]; exact hkl.symm)
    rw [hkj, ← hj]
    linarith
  by_cases hli : l = i
  · have hk := rightBound k (by rw [← hli]; exact hkl)
    rw [hli, ← hi]
    linarith
  linarith [leftBound k hkj, rightBound l hli]

end ClassicalFPP.SectionSix.IntegralDatum
