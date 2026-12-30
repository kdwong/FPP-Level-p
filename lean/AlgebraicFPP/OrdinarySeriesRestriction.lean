import AlgebraicFPP.Symplectic.UnitaryClassificationRules

/-! The induction series of an ordinary unitary factor before lowest-type selection. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
variable {h : Type} [LieRing h] [LieAlgebra ℂ h] {p q : ℕ}
variable {D g : Type} [CommRing D] [HopfAlgebra ℂ D] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates D g} [P.Presentation]

/-- One simple subquotient of the ordinary induction occurs in the
restriction to the indicated Lie algebra after scalar translation.
No lowest-type condition is imposed on this subquotient. -/
def OrdinarySeriesRestriction (f : h ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q) (j : h → g)
    (Z : Representations.{0} P) (u : ℝ) (d : UnitaryBlockDatum p q) : Prop :=
  ∃ (A l : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A) (_ : LieRing l)
    (_ : LieAlgebra ℂ l) (M : GKCoordinates (ℂ ⊗[ℝ] A) l) (_ : M.Presentation)
    (F : UnitarySignatureContext M p q) (C : UnitaryMatrixCoordinates F)
    (X : Representations.{0} M),
    C.IsStandard ∧ C.ClassificationRules ∧ X.IsIrreducible ∧ C.InInducedSeries d X ∧
    ∃ T : X.V →ₗ[ℂ] Z.V, T ≠ 0 ∧
      ∀ x v, T (X.action (C.lie.symm (f x)) v) +
        (-(u : ℂ) * (f x).trace) • T v = Z.action (j x) (T v)


end ClassicalFPP
