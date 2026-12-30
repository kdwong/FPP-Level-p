import AlgebraicFPP.Symplectic.UnitaryRealCoordinates
import AlgebraicFPP.Symplectic.LowestStandardSeries
import AlgebraicFPP.Symplectic.UnitaryClassificationRules
import AlgebraicFPP.UnitaryStandardImages

/-! A single Harish–Chandra family per unitary signature. -/

noncomputable section
open WithConv Matrix Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {p q : ℕ}

namespace UnitaryHCSeries
attribute [local instance 100] LieRing.ofAssociativeRing

variable (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [P.Presentation] (K : UnitaryCompactCoordinates A p q)
    (E : g ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)

/-- A family of simple Harish–Chandra modules with the specified
matrix coordinates. The hypotheses prescribe lowest types, normalized
induction, the images of lowest lines and induction in stages. -/
def StandardSeries : Prop :=
  ∃ (X : UnitaryHCSeries P p q) (γ : PairConjugation P)
    (C : UnitaryMatrixCoordinates (X.context K γ)),
    C.compact = K ∧ C.lie = E ∧ C.LowestStandardSeries ∧
      C.StandardLowestImages ∧ C.ClassificationRules

variable {P K E}

theorem StandardSeries.realization (h : StandardSeries P K E)
    (hsep : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (γ : PairConjugation P)
    (D : ∀ X : UnitaryHCSeries P p q, UnitaryMatrixCoordinates (X.context K γ))
    (hk : ∀ X, (D X).compact = K) (hl : ∀ X, (D X).lie = E) :
    ∃ X, (D X).LowestStandardSeries ∧ (D X).BlockLanglandsMaps ∧ (D X).ClassificationRules := by
  obtain ⟨X,δ,C,hK,hE,hs,hi,hr⟩ := h
  have hd : δ = γ := C.conjugation_of_coordinates (D X) hsep
    (hK.trans (hk X).symm) (hE.trans (hl X).symm)
  subst δ
  have he : C = D X := UnitaryMatrixCoordinates.equal_of_compact_lie
    (hK.trans (hk X).symm) (hE.trans (hl X).symm)
  subst C
  exact ⟨X,hs,hi.langlands_maps,hr⟩

theorem StandardSeries.induction (h : StandardSeries P K E) :
    ∃ (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
      C.IsStandard ∧ C.ClassificationRules ∧ C.BlockLanglandsMaps := by
  obtain ⟨X,γ,C,hK,_,hs,hi,hr⟩ := h
  exact ⟨_,C,X.standard K γ C hK (C.realizes_of_lowest_series hs),hr,hi.langlands_maps⟩

end UnitaryHCSeries
end ClassicalFPP
