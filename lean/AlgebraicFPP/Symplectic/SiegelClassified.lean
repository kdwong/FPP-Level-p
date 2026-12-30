import AlgebraicFPP.Symplectic.SiegelSelectionBySections
import AlgebraicFPP.Symplectic.SiegelDuality
import AlgebraicFPP.Symplectic.UnitaryClassificationRules
import AlgebraicFPP.Symplectic.UnitaryRealCoordinates

/-! One unitary classification in fixed matrix coordinates supplies
every Siegel selection. No image statement for the angular type of a
principal series is included. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    (L := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))



/-- Classification of the unitary group in its given compact and Lie
coordinates, independently of any ambient lowest type. -/
def SiegelUnitaryClassification (p q : ℕ) : Prop :=
  ∃ (F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q)
    (C : UnitaryMatrixCoordinates F),
    C.compact = compactUnitaryFactorCoordinates p q ∧
    C.lie = quaternionicSiegelMatrixCoordinates p q ∧
    C.IsStandard ∧ C.ClassificationRules

theorem SiegelUnitaryClassification.conjugate {p q : ℕ}
    (h : SiegelUnitaryClassification p q) : SiegelConjugateInputs p q := by
  obtain ⟨F,C,hK,hE,std,rules⟩ := h
  intro α β ha hb i
  let γ := quaternionicSiegelUnitaryConjugation p q α β ha hb i
  let G : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q :=
    { F with conjugation := γ }
  have hγ : F.conjugation = γ :=
    C.conjugation_of_coordinates (siegelMatrixCoordinates p q α β ha hb i G rfl)
      (compactUnitaryFactor_pointsSeparate p q) hK hE
  have hC : C = siegelMatrixCoordinates p q α β ha hb i F hγ :=
    UnitaryMatrixCoordinates.equal_of_compact_lie hK hE
  subst C
  let U := siegelMatrixCoordinates p q α β ha hb i F hγ
  refine ⟨F,hγ,std,siegel_selection_of_subquotients α β ha hb i F hγ std,?_,
    rules.induction⟩
  exact U.conjugateParameters_of_series (compactUnitaryFactor_pointsSeparate p q)
    std (siegelCompact_unique α β ha hb i) (U.conjugate_series _ std) rules.packet

end ClassicalFPP.SectionFive
