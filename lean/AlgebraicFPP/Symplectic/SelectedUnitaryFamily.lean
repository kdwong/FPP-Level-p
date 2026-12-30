import AlgebraicFPP.Symplectic.UnitaryConjugateSeries

/-! Identification of a selected irreducible by its occurrence in the
induced series and its prescribed lowest type. -/

noncomputable section
open CategoryTheory ClassicalFPP.SectionFour
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}


open UnitaryBlockDatum RationalComodule

namespace UnitaryMatrixCoordinates

variable {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}

theorem selected_iso (std : C.IsStandard)
    (packet : ∀ e : UnitaryBlockDatum p q, e.IsValid → Nonempty (C.TemperedPacket e))
    (hd : d.IsValid) {Y : Representations.{0} P}
    (irr : Y.IsIrreducible) (mem : C.InInducedSeries d Y)
    (low : F.IsLowestOnModule Y d.lowestWeight) :
    Nonempty (F.representation d ≅ Y) := by
  obtain ⟨R⟩ := packet d hd
  exact R.unique_at_lowest hd (oriented_member (d := d) std (fun _ ↦ false) hd)
    ⟨irr,mem,fun _ ↦ false,hd,low⟩ (std.2.2 _ hd).1 low

end UnitaryMatrixCoordinates
end ClassicalFPP
