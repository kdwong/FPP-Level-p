import AlgebraicFPP.UnitaryInductionInputs
import AlgebraicFPP.UnitaryStandardImages

/-! Ordinary standard modules in the hypotheses common to the unitary summands. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

/-- Unitary classification inputs together with the ordinary
standard module theorem on the inducing Levis. No comparison with
a preassigned simple quotient is included among the hypotheses. -/
def UnitaryStandardInputs : Prop :=
  ∀ p q : ℕ, 0 < p + q →
    ∃ (A g : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A) (_ : LieRing g)
      (_ : LieAlgebra ℂ g) (P : GKCoordinates (ℂ ⊗[ℝ] A) g) (_ : P.Presentation)
      (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
      C.IsStandard ∧ C.ClassificationRules ∧ C.StandardLowestImages

theorem UnitaryStandardInputs.induction (h : UnitaryStandardInputs) : UnitaryInductionInputs := by
  intro p q hn
  obtain ⟨A,g,ra,ha,lg,ag,P,R,F,C,hs,hc,hl⟩ := h p q hn
  exact ⟨A,g,ra,ha,lg,ag,P,R,F,C,hs,hc,UnitaryMatrixCoordinates.StandardLowestImages.langlands_maps hl⟩

end ClassicalFPP
