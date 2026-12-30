import AlgebraicFPP.Symplectic.UnitaryStandardSeries
import ClassicalFPP.SectionFiveQuaternionicSiegelPair
import AlgebraicFPP.UnitaryInductionInputs

/-! The standard unitary family on the real Siegel factor, independently of the lowest weight. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 720000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

abbrev SiegelStandardSeries (p q : ℕ) : Prop :=
  UnitaryHCSeries.StandardSeries (originalQuaternionicSiegelPair p q)
    (compactUnitaryFactorCoordinates p q) (quaternionicSiegelMatrixCoordinates p q)

/-- The very same unitary families supply the induction hypotheses
for the positive factors of the orthogonal groups. -/
theorem induction_inputs_of_siegel
    (h : ∀ p q : ℕ, 0 < p + q → SiegelStandardSeries p q) :
    UnitaryInductionInputs := by
  intro p q hp
  exact ⟨CompactUnitaryFactorAlgebra p q,quaternionicSiegelComplexLie p q,
    inferInstance,inferInstance,inferInstance,inferInstance,originalQuaternionicSiegelPair p q,
    inferInstance,(h p q hp).induction⟩

end ClassicalFPP.SectionFive
