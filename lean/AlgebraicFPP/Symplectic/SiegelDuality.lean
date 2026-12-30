import AlgebraicFPP.Symplectic.UnitaryIntervalInertia
import AlgebraicFPP.Symplectic.SiegelClassification
import AlgebraicFPP.Symplectic.UnitaryDualForms
import AlgebraicFPP.Symplectic.SiegelCompactUnique

/-! The unitary classification on the Siegel Levi with the conjugate-module rule. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 5100000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal compactUnitaryFactorCoordinates

/-- Standard matrix coordinates, identification of the selected representation,
conjugation of Hermitian parameters and the interval assertions of Section 3. -/
def SiegelConjugateInputs (p q : ℕ) : Prop :=
  ∀ (α : Weight p) (β : Weight q) (ha : Antitone α) (hb : Antitone β)
    (i : Fin p ⊕ Fin q),
    ∃ (F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q)
      (hγ : F.conjugation = quaternionicSiegelUnitaryConjugation p q α β ha hb i),
      (siegelMatrixCoordinates p q α β ha hb i F hγ).IsStandard ∧
      SiegelSelection α β ha hb i F ∧ F.ConjugateParameters (compactUnitaryFactor_pointsSeparate p q) ∧ F.CompactInductionInputs

theorem SiegelConjugateInputs.unitaryInputs {p q : ℕ}
    (h : SiegelConjugateInputs p q) : SiegelUnitaryInputs p q := by
  intro α β ha hb i
  obtain ⟨F,hγ,std,sel,star,intervals⟩ := h α β ha hb i
  refine ⟨F,hγ,std,sel,?_,intervals.chainIntervals⟩
  exact UnitarySignatureContext.dual_forms_of_conjugate
    (compactUnitaryFactor_pointsSeparate p q) (siegelMatrixCoordinates p q α β ha hb i F hγ)
    std (siegelCompact_unique α β ha hb i) star

end ClassicalFPP.SectionFive
