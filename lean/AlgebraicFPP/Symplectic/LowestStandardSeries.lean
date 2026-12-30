import AlgebraicFPP.Symplectic.StandardCharacter

/-! For a family selected by standard induction and its lowest
compact type, the central character is a consequence. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.UnitaryMatrixCoordinates

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)

theorem character_of_induction {d : UnitaryBlockDatum p q}
    (hd : d.IsValid) (h : C.HasInducedBlockData d) :
    ∃ Λ : Fin (p + q) → ℝ, (List.ofFn Λ).Perm d.signedCoordinateList ∧
      C.HasMatrixInfinitesimalCharacter (F.representation d) Λ := by
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := h
  let r := d.lowerOrder Q.order
  exact ⟨_,d.splitCoordinate_perm hd r.slot,Q.selected_character r hQ⟩

def LowestStandardSeries : Prop :=
  ∀ d : UnitaryBlockDatum p q, d.IsValid →
    F.IsLowest d d.lowestWeight ∧ C.HasInducedBlockData d

theorem realizes_of_lowest_series (h : C.LowestStandardSeries) : C.RealizesBlockData := by
  intro d hd
  obtain ⟨hl,hi⟩ := h d hd
  exact ⟨hl,C.character_of_induction hd hi,hi⟩

end ClassicalFPP.UnitaryMatrixCoordinates
