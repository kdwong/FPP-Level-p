import AlgebraicFPP.Symplectic.SiegelClassification

/-! Standard unitary realizations in the compact coordinates of the Siegel Levi. -/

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

/-- Existence of the standard unitary family on the given Siegel coordinates. -/
def SiegelStandard (p q : ℕ) : Prop :=
  ∀ (α : Weight p) (β : Weight q) (ha : Antitone α) (hb : Antitone β)
    (i : Fin p ⊕ Fin q),
    ∃ (F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q)
      (hγ : F.conjugation = quaternionicSiegelUnitaryConjugation p q α β ha hb i),
      (siegelMatrixCoordinates p q α β ha hb i F hγ).IsStandard

theorem SiegelUnitaryInputs.standard {p q : ℕ} (h : SiegelUnitaryInputs p q) :
    SiegelStandard p q := by
  intro α β ha hb i
  obtain ⟨F,hγ,std,_⟩ := h α β ha hb i
  exact ⟨F,hγ,std⟩

end ClassicalFPP.SectionFive
