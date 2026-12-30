import AlgebraicFPP.Symplectic.SiegelBlockLabels
import ClassicalFPP.SectionFourUnitaryDatumTranslation

/-! Removing a common determinant character from a unitary block label. -/

noncomputable section
open ClassicalFPP.SectionFour
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFive.SiegelBlocks

theorem BlockCharacter.untwisted {p q : ℕ} {d : UnitaryBlockDatum p q} {n : ℕ}
    {u : Fin p ⊕ Fin q → ℂ} (h : BlockCharacter d n u) :
    BlockCharacter (translateUnitaryDatum d (-(n : ℤ))) 0 u := by
  obtain ⟨e,hs,he⟩ := h
  refine ⟨e,hs,?_⟩
  intro i
  let j : d.SplitSlot := i
  refine (he j).trans ?_
  change (d.leviContent j.1 : ℂ) + (d.splitExponent j : ℂ) - (n : ℂ) =
    ((translateUnitaryDatum d (-(n : ℤ))).leviContent j.1 : ℂ) +
      (d.splitExponent j : ℂ) - (0 : ℕ)
  rw [translateUnitaryDatum_leviContent]
  push_cast
  ring

end ClassicalFPP.SectionFive.SiegelBlocks
