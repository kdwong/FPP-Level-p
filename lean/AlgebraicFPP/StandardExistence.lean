import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SiegelMatrixCoordinates
import AlgebraicFPP.Symplectic.UnitaryReferenceContext
import AlgebraicFPP.UnitaryProductStandard
import AlgebraicFPP.UnitarySummandInputs

/-! Standard unitary realizations in all nonempty signatures, including the compact cases. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1590000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
open SectionFive SectionSix UnitaryMatrixCoordinates

/-- The auxiliary choice of a Siegel presentation specifies the pair
and its real form. The representations of the resulting family are
selected from block induction by their prescribed lowest types. -/
theorem unitary_realizations : UnitaryRealizations := by
  intro p q hpq
  let i : Fin p ⊕ Fin q := finSumFinEquiv.symm ⟨0,hpq⟩
  let α : SectionFive.Weight p := fun _ ↦ 0
  let β : SectionFive.Weight q := fun _ ↦ 0
  have ha : Antitone α := fun _ _ _ ↦ le_rfl
  have hb : Antitone β := fun _ _ _ ↦ le_rfl
  let γ := quaternionicSiegelUnitaryConjugation p q α β ha hb i
  let F := UnitarySignatureContext.reference (compactUnitaryFactorCoordinates p q) γ
  let C := siegelMatrixCoordinates p q α β ha hb i F rfl
  obtain ⟨G,D,_,_,_,hs⟩ := C.exists_product_standard rfl
  exact ⟨CompactUnitaryFactorAlgebra p q,quaternionicSiegelComplexLie p q,
    inferInstance,inferInstance,inferInstance,inferInstance,
    originalQuaternionicSiegelPair p q,inferInstance,G,D,hs⟩

end ClassicalFPP
