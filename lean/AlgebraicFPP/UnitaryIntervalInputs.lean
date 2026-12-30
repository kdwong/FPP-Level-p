import AlgebraicFPP.UnitaryTemperedSum
import AlgebraicFPP.UnitaryClassificationInputs

/-! Reduction of the common unitary classification hypotheses to interval induction. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open UnitaryBlockDatum SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}

namespace UnitaryMatrixCoordinates

/-- For the standard realization the classification rules reduce
to induction on the flat intervals. -/
theorem classification_of_interval_induction (std : C.IsStandard)
    (h : F.IntervalInduction) : C.ClassificationRules :=
  ⟨h,fun _ hd ↦ tempered_of_standard std hd⟩

theorem classification_iff_interval_induction (std : C.IsStandard) :
    C.ClassificationRules ↔ F.IntervalInduction :=
  ⟨fun h ↦ h.stages,classification_of_interval_induction std⟩

end UnitaryMatrixCoordinates

/-- Standard unitary realizations together with the interval
induction assertion, for every nonzero signature. -/
def UnitaryIntervalInputs : Prop :=
  ∀ p q : ℕ, 0 < p + q →
    ∃ (A g : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A) (_ : LieRing g)
      (_ : LieAlgebra ℂ g) (P : GKCoordinates (ℂ ⊗[ℝ] A) g) (_ : P.Presentation)
      (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
      C.IsStandard ∧ F.IntervalInduction

theorem UnitaryIntervalInputs.classification (h : UnitaryIntervalInputs) :
    UnitaryClassificationInputs := by
  intro p q hn
  obtain ⟨A,g,ra,ha,lg,ag,P,R,F,C,hs,hi⟩ := h p q hn
  exact ⟨A,g,ra,ha,lg,ag,P,R,F,C,hs,
    UnitaryMatrixCoordinates.classification_of_interval_induction hs hi⟩

theorem UnitaryClassificationInputs.intervals (h : UnitaryClassificationInputs) :
    UnitaryIntervalInputs := by
  intro p q hn
  obtain ⟨A,g,ra,ha,lg,ag,P,R,F,C,hs,hc⟩ := h p q hn
  exact ⟨A,g,ra,ha,lg,ag,P,R,F,C,hs,hc.stages⟩

end ClassicalFPP
