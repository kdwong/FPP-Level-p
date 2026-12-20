import ClassicalFPP.SectionFourCoarseOuterRows

/-! Ambient dominance for a separated content chain with one free outer row. -/

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

private theorem adjacent_gap_of_content_gap {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (k : Fin n)
    (hgap : 1 < signedContent μ k.castSucc - signedContent μ k.succ) :
    μ k.succ + 1 ≤ μ k.castSucc := by
  have hb := adjacent_content_bound μ hμ k
  have hr : (μ k.succ : ℝ) < μ k.castSucc := by linarith
  have hz : μ k.succ < μ k.castSucc := by exact_mod_cast hr
  omega

/-- A free negative coordinate and local dominance on the positive chain
suffice for a raised ambient pair. Other positive chains are separated
by a content gap greater than one. -/
theorem raisedPair_dominant_of_chain_entry {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (s : Fin (n + 1) → ℝ) (a : ℝ)
    (i j : Fin (n + 1)) (hij : i ≠ j) (hi : s i = a)
    (hlocal : AntitoneOn (raisedPair μ i j) {x | s x = a})
    (hfree : ∀ x, x < j → μ j < μ x)
    (hsep : ∀ k : Fin n, s k.castSucc ≠ a → s k.succ = a →
      1 < signedContent μ k.castSucc - signedContent μ k.succ) :
    Antitone (raisedPair μ i j) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro k
  have hm := hμ (Fin.castSucc_le_succ k)
  by_cases hki : k.succ = i
  · by_cases hprev : s k.castSucc = a
    · exact hlocal hprev (hki.symm ▸ hi) (Fin.castSucc_le_succ k)
    · have hg := adjacent_gap_of_content_gap μ hμ k (hsep k hprev (hki.symm ▸ hi))
      have hkj : k.succ ≠ j := fun h ↦ hij (hki.symm.trans h)
      simp only [raisedPair, if_pos hki, if_neg hkj, add_zero]
      split_ifs <;> omega
  · by_cases hkj : k.succ = j
    · have hf : μ k.succ < μ k.castSucc := by
        rw [hkj]
        exact hfree k.castSucc (hkj ▸ (show k.castSucc < k.succ from Fin.castSucc_lt_succ))
      simp only [raisedPair, if_neg hki, if_pos hkj, add_zero]
      split_ifs <;> omega
    · simp only [raisedPair, if_neg hki, if_neg hkj, add_zero]
      split_ifs <;> omega

/-- A free positive coordinate and local dominance on the negative chain
give the lowered pair. The negative-chain exit is the only remaining
outer boundary, and its content gap supplies a strict integer inequality. -/
theorem loweredPair_dominant_of_chain_exit {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (s : Fin (n + 1) → ℝ) (a : ℝ)
    (i j : Fin (n + 1)) (hij : i ≠ j) (hj : s j = -a)
    (hlocal : AntitoneOn (loweredPair μ i j) {x | s x = -a})
    (hfree : ∀ x, i < x → μ x < μ i)
    (hsep : ∀ k : Fin n, s k.castSucc = -a → s k.succ ≠ -a →
      1 < signedContent μ k.castSucc - signedContent μ k.succ) :
    Antitone (loweredPair μ i j) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro k
  have hm := hμ (Fin.castSucc_le_succ k)
  by_cases hkj : k.castSucc = j
  · by_cases hnext : s k.succ = -a
    · exact hlocal (hkj.symm ▸ hj) hnext (Fin.castSucc_le_succ k)
    · have hg := adjacent_gap_of_content_gap μ hμ k (hsep k (hkj.symm ▸ hj) hnext)
      have hki : k.castSucc ≠ i := fun h ↦ hij (h.symm.trans hkj)
      simp only [loweredPair, if_neg hki, if_pos hkj, zero_add]
      split_ifs <;> omega
  · by_cases hki : k.castSucc = i
    · have hf : μ k.succ < μ k.castSucc := by
        rw [hki]
        exact hfree k.succ (hki ▸ (show k.castSucc < k.succ from Fin.castSucc_lt_succ))
      simp only [loweredPair, if_pos hki, if_neg hkj, add_zero]
      split_ifs <;> omega
    · simp only [loweredPair, if_neg hki, if_neg hkj, sub_zero]
      split_ifs <;> omega

end ClassicalFPP.SectionFour
