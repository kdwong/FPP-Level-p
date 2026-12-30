import AlgebraicFPP.UnitaryChainSigns
import AlgebraicFPP.UnitaryLowestMultiplicity
import AlgebraicFPP.UnitaryClassificationInputs

/-! Lowest-type selection, compact multiplicity and signs for a unitary summand. -/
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

/-- The comparisons used for a unitary factor of the Levi. -/
structure SummandRules (C : UnitaryMatrixCoordinates F) : Prop where
  signs : F.ChainSigns
  lowest_once : ∀ (d : UnitaryBlockDatum p q) (hd : d.IsValid),
    (F.compactType d.lowestWeight hd.2.2.2.2.2.2).OccursOnce (F.representation d).coaction
  selected : ∀ d : UnitaryBlockDatum p q, d.IsValid →
    ∀ X : Representations.{0} P, X.IsIrreducible → C.InInducedSeries d X →
    F.IsLowestOnModule X d.lowestWeight → Nonempty (F.representation d ≅ X)

theorem ClassificationRules.summand (cls : C.ClassificationRules) (std : C.IsStandard) :
    C.SummandRules := by
  refine ⟨(C.unitary_inputs std cls).toChainSigns,?_,?_⟩
  · intro d hd
    obtain ⟨D⟩ := cls.tempered d hd
    exact D.lowest_once std hd
  intro d hd X hi hs hl
  obtain ⟨D⟩ := cls.tempered d hd
  have hX : C.PacketMember d X := ⟨hi,hs,fun _ ↦ false,hd,hl⟩
  exact D.packet.unique_at_lowest hd
    (oriented_member (d := d) std (fun _ ↦ false) hd) hX (std.2.2 d hd).1 hl

end UnitaryMatrixCoordinates

/-- Existence of standard realizations in every nonempty signature.
No sign or uniqueness statement is imposed. -/
def UnitaryRealizations : Prop :=
  ∀ p q : ℕ, 0 < p + q →
    ∃ (A g : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A) (_ : LieRing g)
      (_ : LieAlgebra ℂ g) (P : GKCoordinates (ℂ ⊗[ℝ] A) g) (_ : P.Presentation)
      (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
      C.IsStandard

/-- The consequences of the standard realization used on Levi summands. -/
def UnitarySummandInputs : Prop :=
  ∀ p q : ℕ, 0 < p + q →
    ∃ (A g : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A) (_ : LieRing g)
      (_ : LieAlgebra ℂ g) (P : GKCoordinates (ℂ ⊗[ℝ] A) g) (_ : P.Presentation)
      (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
      C.IsStandard ∧ C.SummandRules

theorem UnitaryClassificationInputs.summands (h : UnitaryClassificationInputs) :
    UnitarySummandInputs := by
  intro p q hn
  obtain ⟨A,g,ra,ha,lg,ag,P,R,F,C,hs,hc⟩ := h p q hn
  exact ⟨A,g,ra,ha,lg,ag,P,R,F,C,hs,hc.summand hs⟩

theorem UnitarySummandInputs.realizations (h : UnitarySummandInputs) :
    UnitaryRealizations := by
  intro p q hn
  obtain ⟨A,g,ra,ha,lg,ag,P,R,F,C,hs,_⟩ := h p q hn
  exact ⟨A,g,ra,ha,lg,ag,P,R,F,C,hs⟩

end ClassicalFPP
