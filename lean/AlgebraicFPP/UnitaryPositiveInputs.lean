import AlgebraicFPP.UnitaryInductionInputs
import AlgebraicFPP.UnitaryPositiveImages

/-! Ordinary induction for a unitary factor with the zero face proved directly. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

/-- The standard-module theorem on a unitary block Levi is required
only if some exponent of the prescribed inducing datum is positive. -/
def UnitaryPositiveInputs : Prop :=
  ∀ p q : ℕ, 0 < p + q →
    ∃ (A g : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A) (_ : LieRing g)
      (_ : LieAlgebra ℂ g) (P : GKCoordinates (ℂ ⊗[ℝ] A) g) (_ : P.Presentation)
      (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
      C.IsStandard ∧ C.ClassificationRules ∧ C.PositiveStandardImages

theorem UnitaryPositiveInputs.induction (h : UnitaryPositiveInputs) : UnitaryInductionInputs := by
  intro p q hn
  obtain ⟨A,g,ra,ha,lg,ag,P,R,F,C,hs,hc,hl⟩ := h p q hn
  exact ⟨A,g,ra,ha,lg,ag,P,R,F,C,hs,hc,UnitaryMatrixCoordinates.PositiveStandardImages.langlands_maps hl⟩

end ClassicalFPP
