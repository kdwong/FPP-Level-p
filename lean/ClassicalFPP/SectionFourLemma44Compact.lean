import ClassicalFPP.SectionFourCentralCut

/-! The compact-weight and exterior assertions of Lemma 4.4. -/

noncomputable section

namespace ClassicalFPP.SectionFour

/-- The central compact weight has the asserted normal form, up to
duality, and the two exterior boundary weights satisfy the strict
inequalities of Lemma 4.4. -/
theorem original_lemma44_compact {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) :
    (∃ s j b : ℕ, 2 * s + j + b = centralRank μ ∧
      ((∀ i, centralWeight μ i =
          if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) ∨
        ∀ i, dualWeight (centralWeight μ) i =
          if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)) ∧
    (∀ i : Fin n, i.val + 1 = (positiveIndices μ).card →
      ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card + 1 ≤ μ i) ∧
    (∀ i : Fin n, i.val = n - (negativeIndices μ).card →
      μ i ≤ ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card - 1) := by
  exact ⟨central_normal_form_of_contents μ hμ,
    fun i hi ↦ upper_exterior_weight_bound μ hμ i hi,
    fun i hi ↦ lower_exterior_weight_bound μ hμ i hi⟩

end ClassicalFPP.SectionFour
