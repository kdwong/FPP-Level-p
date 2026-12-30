import AlgebraicFPP.Symplectic.SelectedUnitaryFamily
import ClassicalFPP.SectionFourMatrixInfinitesimalProjection
import ClassicalFPP.SectionFourMatrixShiftedCharacter

/-! The standard series parametrization with no choice of irreducible
constituent included in its hypotheses. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups CategoryTheory ClassicalFPP.SectionFour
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

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Real infinitesimal character in the standard matrix realization. -/
def RealMatrixParameter (C : UnitaryMatrixCoordinates F) (Y : Representations.{0} P) : Prop :=
  ∃ (π : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (UnitaryMatrixLie p q)) →ₐ[ℂ]
        UniversalEnvelopingAlgebra ℂ (matrixDiagonalLie (p+q))) (row : Fin (p+q) → ℝ),
    IsMatrixLowerCartanProjection (p+q) π ∧
      HasInfinitesimalCharacter (C.matrixAction Y)
        (matrixShiftedCartanCharacter (p+q) π (fun i ↦ (row i : ℂ)))

/-- The existence part of the parametrization by a lowest compact type
and a real split parameter, as in Wong, Proposition 4.5 and Definition 4.7. -/
def SeriesExhaustion (C : UnitaryMatrixCoordinates F) : Prop :=
  ∀ (Y : Representations.{0} P), Y.IsHarishChandra → Y.IsIrreducible →
    (∃ H : Y.InvariantHermitianForm F.conjugation, H.toForm.Nondegenerate) →
    C.RealMatrixParameter Y → ∀ ν, F.IsLowestOnModule Y ν →
    ∃ e : UnitaryBlockDatum p q, e.IsValid ∧ ν = e.lowestWeight ∧ C.InInducedSeries e Y

theorem SeriesExhaustion.classify (h : C.SeriesExhaustion) (std : C.IsStandard)
    (packet : ∀ e : UnitaryBlockDatum p q, e.IsValid → Nonempty (C.TemperedPacket e))
    (Y : Representations.{0} P) (hc : Y.IsHarishChandra) (hi : Y.IsIrreducible)
    (hf : ∃ H : Y.InvariantHermitianForm F.conjugation, H.toForm.Nondegenerate)
    (hr : C.RealMatrixParameter Y) (ν : UnitaryWeight p q) (hl : F.IsLowestOnModule Y ν) :
    ∃ e : UnitaryBlockDatum p q, e.IsValid ∧ ν = e.lowestWeight ∧
      Nonempty (F.representation e ≅ Y) := by
  obtain ⟨e,he,rfl,hs⟩ := h Y hc hi hf hr ν hl
  exact ⟨e,he,rfl,selected_iso std packet he hi hs hl⟩

end UnitaryMatrixCoordinates
end ClassicalFPP
