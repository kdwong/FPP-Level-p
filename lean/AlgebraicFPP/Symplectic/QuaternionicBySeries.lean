import AlgebraicFPP.Symplectic.UnitaryClassificationRules
import AlgebraicFPP.Symplectic.QuaternionicClassification
import AlgebraicFPP.Symplectic.SiegelSeries

/-! The quaternionic family with the Siegel selection and conjugation
derived from the untwisted induction and the angular parameters. -/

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


/-- Only the untwisted series membership is specified on the actual
content Levi. Selection of the irreducible constituent is a consequence. -/
def SiegelSeriesInputs (p q : ℕ) : Prop :=
  ∀ (α : Weight p) (β : Weight q) (ha : Antitone α) (hb : Antitone β)
    (i : Fin p ⊕ Fin q),
    ∃ (F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q)
      (hγ : F.conjugation = quaternionicSiegelUnitaryConjugation p q α β ha hb i),
      (siegelMatrixCoordinates p q α β ha hb i F hγ).IsStandard ∧
      SiegelRelativeSeries α β ha hb i F hγ ∧
      (siegelMatrixCoordinates p q α β ha hb i F hγ).ClassificationRules

theorem SiegelSeriesInputs.conjugate {p q : ℕ} (h : SiegelSeriesInputs p q) :
    SiegelConjugateInputs p q := by
  intro α β ha hb i
  obtain ⟨F,hγ,std,series,rules⟩ := h α β ha hb i
  let C := siegelMatrixCoordinates p q α β ha hb i F hγ
  refine ⟨F,hγ,std,SiegelRelativeSeries.selection α β ha hb i F hγ series std rules.packet,?_,rules.induction⟩
  exact C.conjugateParameters_of_series (compactUnitaryFactor_pointsSeparate p q)
    std (siegelCompact_unique α β ha hb i) (C.conjugate_series _ std) rules.packet

theorem firstLevel_quaternionic_of_series
    (hQuaternionicKS : QuaternionicStandardIntertwinersStatement.{0})
    {p q : ℕ}
    (J : PositiveCartan
      (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))))
    (hunit : SiegelSeriesInputs p q)
    (hord : OrdinaryCorrespondenceStatement)
    (hgood : ABPTV.GoodRangeSimple (P := originalQuaternionicSymplecticCartanPair p q)
      (quaternionicCompact_isLinearlyReductive p q)) :
    ABPTV.FirstLevelAssertion (quaternionicCompact_isLinearlyReductive p q)
      (originalQuaternionicCompactWeightData p q) J :=
  firstLevel_quaternionic hQuaternionicKS J hunit.conjugate.unitaryInputs hord hgood

end ClassicalFPP.SectionFive
