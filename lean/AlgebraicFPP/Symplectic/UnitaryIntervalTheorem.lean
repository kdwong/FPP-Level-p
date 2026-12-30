import AlgebraicFPP.Symplectic.UnitaryIntervalInertia
import AlgebraicFPP.Symplectic.UnitaryPieri
import ClassicalFPP.SectionThreeUnitary

/-! Theorem 3.2 from the interval assertions, including the two directions
of the compact Pieri calculation. -/

noncomputable section
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}

theorem standardUnitaryTheorem32_of_intervals
    (h : ∀ (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
      C.IsStandard → ∀ d : UnitaryBlockDatum p q, d.IsValid → ∃ Q, F.IntervalResults d Q) :
    StandardUnitaryTheorem32Statement (p := p) (q := q) P :=
  standardUnitaryTheorem32 (fun F C hC ↦ C.boundary_of_intervals hC (h F C hC))

theorem standardUnitaryTheorem32_of_compact_induction
    (h : ∀ (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
      C.IsStandard → F.CompactInductionInputs) :
    StandardUnitaryTheorem32Statement (p := p) (q := q) P :=
  standardUnitaryTheorem32_of_intervals (fun F C hC ↦ (h F C hC).intervals)

end ClassicalFPP
