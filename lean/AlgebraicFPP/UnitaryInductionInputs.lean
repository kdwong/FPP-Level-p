import AlgebraicFPP.UnitaryLanglandsMaps
import AlgebraicFPP.Symplectic.UnitaryClassificationRules

/-! The unitary hypotheses for a nonzero direct summand. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

/-- Standard unitary coordinates, the classification rules for their
induced series and the minimal principal series assertion on the
inducing block Levi. The signatures are permitted to be definite. -/
def UnitaryInductionInputs : Prop :=
  ∀ p q : ℕ, 0 < p + q →
    ∃ (A g : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A) (_ : LieRing g)
      (_ : LieAlgebra ℂ g) (P : GKCoordinates (ℂ ⊗[ℝ] A) g) (_ : P.Presentation)
      (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
      C.IsStandard ∧ C.ClassificationRules ∧ C.BlockLanglandsMaps

end ClassicalFPP
