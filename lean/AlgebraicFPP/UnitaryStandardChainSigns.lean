import AlgebraicFPP.UnitaryChainSigns
import AlgebraicFPP.UnitaryStandardTheorems

/-! The two ends, fundamental gap, duality and Pieri in standard coordinates. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
open UnitaryBlockDatum UnitaryRows

theorem chain_signs_of_standard (std : C.IsStandard) : F.ChainSigns := by
  refine ⟨?_,?_,fundamental_of_standard std,C.directional_pieri std.1.1 std.2.1,
    dual_forms_of_standard std⟩
  · intro d H a r hd hn fit free all
    exact balanced_at_ends std hd hn.2.2 fit free all
  intro d H a b r hd _ hn ℓ h gap low ab hit flat free stop
  exact crossing_at_ends std hd hn.2.2 gap (low b) ab hit flat free stop

end UnitaryMatrixCoordinates

end ClassicalFPP
