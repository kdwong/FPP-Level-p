import AlgebraicFPP.Symplectic.UnitaryConjugateLowest
import AlgebraicFPP.Symplectic.ConjugateSimple
import AlgebraicFPP.Symplectic.UnitaryTemperedPacket
import AlgebraicFPP.Symplectic.UnitaryDualForms

/-! Conjugation of the selected unitary constituent. -/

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

/-- Two irreducible constituents of the same induced representation
containing the prescribed lowest type have the same joint character. -/
theorem TemperedPacket.unique_at_lowest {C : UnitaryMatrixCoordinates F}
    {d : UnitaryBlockDatum p q} (R : C.TemperedPacket d) (hd : d.IsValid)
    {X Y : Representations.{0} P} (hX : C.PacketMember d X) (hY : C.PacketMember d Y)
    (lx : F.IsLowestOnModule X d.lowestWeight) (ly : F.IsLowestOnModule Y d.lowestWeight) :
    Nonempty (X ≅ Y) := by
  apply R.separates X hX Y hY
  intro k
  exact ⟨_,R.scalar hX (fun _ ↦ false) hd lx k,R.scalar hY (fun _ ↦ false) hd ly k⟩

variable (C : UnitaryMatrixCoordinates F) (sep : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))

/-- On Hermitian parameters the conjugated module occurs as a
subquotient of the principal series for the reversed and negated rows. -/
def ConjugateSeries : Prop :=
  ∀ d : UnitaryBlockDatum p q, d.IsValid →
    (∃ H : (F.representation d).InvariantHermitianForm F.conjugation, H.toForm.Nondegenerate) →
    C.InInducedSeries d.dual ((F.representation d).conjugateModule F.conjugation sep)

theorem conjugateParameters_of_series (std : C.IsStandard)
    (uniq : ∀ (τ δ : CompactType A) (μ : UnitaryWeight p q),
      C.compact.HasHighestWeight τ μ → C.compact.HasHighestWeight δ μ →
      CompactTypesEquivalent τ δ)
    (h : C.ConjugateSeries sep)
    (pack : ∀ d : UnitaryBlockDatum p q, d.IsValid → Nonempty (C.TemperedPacket d)) :
    F.ConjugateParameters sep := by
  intro d hd hH
  have hv := d.dual_valid hd
  obtain ⟨R⟩ := pack d.dual hv
  let Y := (F.representation d).conjugateModule F.conjugation sep
  have hl : F.IsLowestOnModule Y d.dual.lowestWeight := by
    rw [d.dual_lowest]
    exact C.conjugate_lowest sep std uniq (F.representation d) d.lowestWeight (std.2.2 _ hd).1
  have hY : C.PacketMember d.dual Y :=
    ⟨(Representations.conjugateModule_irreducible_iff F.conjugation sep _).mpr
       (F.irreducible d hd), h d hd hH, fun _ ↦ false,hv,hl⟩
  exact R.unique_at_lowest hv (oriented_member (d := d.dual) std (fun _ ↦ false) hv)
    hY (std.2.2 _ hv).1 hl

end UnitaryMatrixCoordinates
end ClassicalFPP
