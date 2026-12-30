import AlgebraicFPP.UnitarySummandInputs
import AlgebraicFPP.UnitaryStandardChainSigns
import AlgebraicFPP.UnitaryPacketMultiplicity
import AlgebraicFPP.UnitarySelectionUnique

/-! All assertions on a unitary summand follow from its standard realization. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule

namespace UnitaryMatrixCoordinates

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}

theorem summand_rules_of_standard (std : C.IsStandard) : C.SummandRules :=
  ⟨chain_signs_of_standard std,fun _ hd ↦ lowest_once_of_standard std hd,
    fun _ hd _ hi hs hl ↦ selected_of_standard std hd hi hs hl⟩

end UnitaryMatrixCoordinates

theorem UnitaryRealizations.summands (h : UnitaryRealizations) :
    UnitarySummandInputs := by
  intro p q hn
  obtain ⟨A,g,ra,ha,lg,ag,P,R,F,C,hs⟩ := h p q hn
  exact ⟨A,g,ra,ha,lg,ag,P,R,F,C,hs,UnitaryMatrixCoordinates.summand_rules_of_standard hs⟩

theorem unitarySummandInputs_iff_realizations :
    UnitarySummandInputs ↔ UnitaryRealizations :=
  ⟨UnitarySummandInputs.realizations,UnitaryRealizations.summands⟩

end ClassicalFPP
