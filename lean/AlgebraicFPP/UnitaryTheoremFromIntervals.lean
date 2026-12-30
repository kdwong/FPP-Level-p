import AlgebraicFPP.UnitaryStandardReversal
import AlgebraicFPP.UnitaryStandardDuality
import AlgebraicFPP.Symplectic.IntervalInduction
import AlgebraicFPP.Symplectic.UnitaryIntervalTheorem

/-! Theorem 3.1 under the interval hypotheses of the boundary assertion. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}

/-- The boundary assertion suffices for all four parts of Theorem 3.1.
Selection, reversal and duality follow from the standard realization. -/
theorem unitary_inputs_of_boundary (std : C.IsStandard)
    (h : F.BoundaryInputs) : F.UnitaryInputs := by
  refine ⟨h,fun d k hd hk ↦ reversed_iso_iff_lowest std hd k hk,?_,dual_forms_of_standard std⟩
  intro d k hd hk
  exact (reversed_iso_iff_lowest std hd k hk).symm.trans
    (reversed_iso_iff_positive std hd k hk)

theorem unitary_inputs_of_intervals (std : C.IsStandard)
    (h : ∀ d : UnitaryBlockDatum p q, d.IsValid → ∃ Q, F.IntervalResults d Q) :
    F.UnitaryInputs :=
  unitary_inputs_of_boundary std (C.boundary_of_intervals std h)

theorem unitary_inputs_of_interval_induction (std : C.IsStandard) (h : F.IntervalInduction) :
    F.UnitaryInputs := unitary_inputs_of_intervals std h.compact.intervals

end UnitaryMatrixCoordinates

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}

/-- The standard unitary statement follows from the interval form
comparisons and compact actions alone. -/
theorem standardUnitaryTheorem31_of_intervals
    (h : ∀ (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
      C.IsStandard → ∀ d : UnitaryBlockDatum p q, d.IsValid → ∃ Q, F.IntervalResults d Q) :
    StandardUnitaryTheorem31Statement (p := p) (q := q) P :=
  standardUnitaryTheorem31 (fun F C hC ↦
    UnitaryMatrixCoordinates.unitary_inputs_of_intervals hC (h F C hC))

theorem standardUnitaryTheorem31_of_interval_induction
    (h : ∀ (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
      C.IsStandard → F.IntervalInduction) :
    StandardUnitaryTheorem31Statement (p := p) (q := q) P :=
  standardUnitaryTheorem31 (fun F C hC ↦
    UnitaryMatrixCoordinates.unitary_inputs_of_interval_induction hC (h F C hC))

end ClassicalFPP
