import ClassicalFPP.SectionFourFoldedNilradicalWeights

/-! The symplectic half-root sum on the coroot of two adjacent lines. -/

noncomputable section

open scoped BigOperators

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- At adjacent positive singleton grades, the symplectic half-root
sum pairs to one with the coroot of the exchange of the two lines.
The compact contribution changes by two and the noncompact contributions
at the two lines are equal. -/
theorem symplectic_halfRoot_adjacent_lines
    {I : Type*} [Fintype I] [DecidableEq I] (c : I → ℝ) (p q : I)
    (h₀ : ∀ j, 0 ≤ c j) (hq : 0 < c q) (hpq : c q < c p)
    (hadj : ∀ j, j ≠ p → j ≠ q → c j < c q ∨ c p < c j) :
    (1 / 2 : ℂ) *
      (∑ i, (((∑ j, gradingSign (c i - c j)) +
        symplecticRadicalWeightCoefficient c i : ℤ) : ℂ) *
        (((Pi.single p (1 : ℂ) : I → ℂ) - (Pi.single q (1 : ℂ) : I → ℂ)) i)) = 1 := by
  have hp : 0 < c p := hq.trans hpq
  have hpq' : p ≠ q := fun e ↦ (lt_irrefl (c q)) (e ▸ hpq)
  have hcoeff (i : I) (hi : 0 < c i) :
      symplecticRadicalWeightCoefficient c i = (Fintype.card I : ℤ) + 1 := by
    simp only [symplecticRadicalWeightCoefficient, gradingSign_of_pos hi,
      gradingSign_of_pos (add_pos_of_pos_of_nonneg hi (h₀ _))]
    simp
  have hdiff (i : I) : gradingSign (c p - c i) - gradingSign (c q - c i) =
      (if i = p then (1 : ℤ) else 0) + (if i = q then 1 else 0) := by
    by_cases hip : i = p
    · subst i
      simp [gradingSign, hpq', sub_neg.mpr hpq, not_lt_of_ge (sub_neg.mpr hpq).le]
    · by_cases hiq : i = q
      · subst i
        simp [gradingSign, hpq'.symm, sub_pos.mpr hpq]
      · rcases hadj i hip hiq with h | h
        · simp [hip, hiq, gradingSign_of_pos (sub_pos.mpr (h.trans hpq)),
            gradingSign_of_pos (sub_pos.mpr h)]
        · simp [hip, hiq, gradingSign_of_neg (sub_neg.mpr h),
            gradingSign_of_neg (sub_neg.mpr (hpq.trans h))]
  have hs : (∑ j, gradingSign (c p - c j)) - (∑ j, gradingSign (c q - c j)) = 2 := by
    simp_rw [← Finset.sum_sub_distrib, hdiff, Finset.sum_add_distrib]
    simp
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, hcoeff p hp, hcoeff q hq]
  rw [← mul_sub, ← Int.cast_sub]
  have he : ((∑ j, gradingSign (c p - c j)) + ((Fintype.card I : ℤ) + 1)) -
      ((∑ j, gradingSign (c q - c j)) + ((Fintype.card I : ℤ) + 1)) = 2 := by omega
  rw [he]
  norm_num

end ClassicalFPP.SectionFour

