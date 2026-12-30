import AlgebraicFPP.UnitaryReferenceProduct
import AlgebraicFPP.UnitaryStandardGeometry
import AlgebraicFPP.UnitaryAllInductionCoordinates

/-! A standard realization on an algebraic pair with the prescribed unitary coordinates. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionFive SectionSix ABPTV UnitaryPieri
variable {p q : ℕ} {g : Type} [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q) g} [R : P.Presentation]

theorem exists_product_standard {γ : PairConjugation P}
    (C : UnitaryMatrixCoordinates (UnitarySignatureContext.reference
      (compactUnitaryFactorCoordinates p q) γ))
    (he : C.compact = compactUnitaryFactorCoordinates p q) :
    ∃ (G : UnitarySignatureContext P p q) (D : UnitaryMatrixCoordinates G),
      D.compact = C.compact ∧ D.lie = C.lie ∧ G.conjugation = γ ∧ D.IsStandard := by
  letI := product_finite_type p q
  exact standard_of_induction_coordinates (C.reference_compact he)
    (C.reference_tangent he)
    (C.has_induction_coordinates (compactProduct p q) (C.product_conjugation he))

end UnitaryMatrixCoordinates

end ClassicalFPP
