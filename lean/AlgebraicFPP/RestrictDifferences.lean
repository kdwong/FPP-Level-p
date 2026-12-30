import AlgebraicFPP.SymmetricPlanes

/-! Restriction to complete compact content blocks. -/

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionSix

variable {I J : Type*} [Fintype I] [Fintype J] {c u : J → ℝ}

/-- Negation symmetry descends to any union of fibres of the label map. -/
theorem SymmetricDifferences.restrict (h : SymmetricDifferences c u) (e : I ↪ J)
    (complete : ∀ i j, c j = c (e i) → j ∈ Set.range e) :
    SymmetricDifferences (c ∘ e) (u ∘ e) := by
  intro F hF
  let G (z t : ℝ) := if z ∈ Set.range (c ∘ e) then F z t else 0
  have hs (w : J → ℝ) :
      (∑ i, F (c (e i)) (w (e i))) = ∑ j, G (c j) (w j) := by
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro j hj
      refine if_neg ?_
      rintro ⟨i,hi⟩
      exact hj (complete i j hi.symm)
    · intro i
      exact (if_pos (show c (e i) ∈ Set.range (c ∘ e) from ⟨i, rfl⟩)).symm
  exact (hs u).trans ((h G (by simp [G,hF])).trans (hs (-u)).symm)

end ClassicalFPP.SectionSix
