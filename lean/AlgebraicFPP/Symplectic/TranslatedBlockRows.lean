import AlgebraicFPP.Symplectic.UnitaryWeightBlocks

/-! Reconstruct the split exponents on an interval of unitary blocks
after a common translation of all the centres. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 560000

namespace ClassicalFPP.UnitaryWeight
open SectionSix

variable {p q : ℕ} (u : UnitaryWeight p q) (hu : u.IsDominantIntegral)
  (c v : Fin p ⊕ Fin q → ℝ) (t : ℝ)

include hu in
theorem labelled_of_translated_rows
    (hp : ∀ j, c j ≠ 0)
    (hc : ∀ d : UnitaryBlockDatum p q, d.IsValid → u = d.lowestWeight →
      ∀ j, d.rowContent j = c j + t)
    (hs : SymmetricDifferences c (fun j ↦ v j - c j)) :
    ∃ d : UnitaryBlockDatum p q, d.IsValid ∧ u = d.lowestWeight ∧
      d.LabelledCharacter (fun j ↦ v j + t) := by
  obtain ⟨d,hd,he⟩ := hu.blocks
  have hr := hc d hd he.symm
  have h (F : ℝ → ℝ → ℕ) :
      (∑ j, F (d.rowContent j) (v j + t - d.rowContent j)) =
        ∑ j, F (d.rowContent j) (-(v j + t - d.rowContent j)) := by
    let G (x y : ℝ) := if x = 0 then 0 else F (x + t) y
    have hG := hs G (fun y ↦ if_pos rfl)
    simpa only [hr,add_sub_add_right_eq_sub,G,if_neg (hp _)] using hG
  obtain ⟨e,h₁,h₂,h₃⟩ := d.of_row_symmetry hd (fun j ↦ v j + t) h
  exact ⟨e,h₁,(h₂.trans he).symm,h₃⟩

end ClassicalFPP.UnitaryWeight
