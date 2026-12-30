import AlgebraicFPP.UnitarySummandInputs

/-! A unitary classification in a fixed signature. The choice of compact
coordinate ring and complex Lie algebra is made just once. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 860000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

/-- One standard realization of the unitary family of the given signature. -/
structure UnitaryClassification (p q : ℕ) where
  A : Type
  [ring : CommRing A]
  [hopf : HopfAlgebra ℝ A]
  g : Type
  [bracket : LieRing g]
  [algebra : LieAlgebra ℂ g]
  pair : GKCoordinates (ℂ ⊗[ℝ] A) g
  [presentation : pair.Presentation]
  family : UnitarySignatureContext pair p q
  coordinates : UnitaryMatrixCoordinates family
  standard : coordinates.IsStandard

attribute [instance] UnitaryClassification.ring UnitaryClassification.hopf
  UnitaryClassification.bracket UnitaryClassification.algebra
  UnitaryClassification.presentation

theorem UnitaryRealizations.at_signature (h : UnitaryRealizations)
    (p q : ℕ) (hn : 0 < p+q) : Nonempty (UnitaryClassification p q) := by
  obtain ⟨A,g,ra,ha,lg,ag,P,R,F,C,std⟩ := h p q hn
  exact ⟨@UnitaryClassification.mk p q A ra ha g lg ag P R F C std⟩

theorem UnitaryClassificationInputs.at_signature (h : UnitaryClassificationInputs)
    (p q : ℕ) (hn : 0 < p+q) : Nonempty (UnitaryClassification p q) :=
  h.summands.realizations.at_signature p q hn

end ClassicalFPP
