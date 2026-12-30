import AlgebraicFPP.UnitaryInductionInputs

/-! The unitary hypotheses without a principal series quotient assumption. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

/-- The classification of the unitary group in each nonzero
signature, including the two definite signatures. -/
def UnitaryClassificationInputs : Prop :=
  ∀ p q : ℕ, 0 < p + q →
    ∃ (A g : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A) (_ : LieRing g)
      (_ : LieAlgebra ℂ g) (P : GKCoordinates (ℂ ⊗[ℝ] A) g) (_ : P.Presentation)
      (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
      C.IsStandard ∧ C.ClassificationRules

theorem UnitaryInductionInputs.classification (h : UnitaryInductionInputs) :
    UnitaryClassificationInputs := by
  intro p q hn
  obtain ⟨A,g,ra,ha,lg,ag,P,R,F,C,hs,hc,_⟩ := h p q hn
  exact ⟨A,g,ra,ha,lg,ag,P,R,F,C,hs,hc⟩

end ClassicalFPP
