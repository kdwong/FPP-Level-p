import AlgebraicFPP.Symplectic.LowestStandardSeries
import AlgebraicFPP.Symplectic.SiegelFineLanglands
import AlgebraicFPP.Symplectic.QuaternionicBySeries
import AlgebraicFPP.Symplectic.UnitaryHCSeries

/-! The Siegel factors with canonical compact and tangent representations. -/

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


def SiegelHCSeries (p q : ℕ) : Prop :=
  ∀ (α : Weight p) (β : Weight q) (ha : Antitone α) (hb : Antitone β)
    (i : Fin p ⊕ Fin q),
    ∃ X : UnitaryHCSeries (originalQuaternionicSiegelPair p q) p q,
      let F := X.context (compactUnitaryFactorCoordinates p q)
        (quaternionicSiegelUnitaryConjugation p q α β ha hb i)
      let C := siegelMatrixCoordinates p q α β ha hb i F rfl
      C.LowestStandardSeries ∧ C.BlockLanglandsMaps ∧ C.ClassificationRules

theorem SiegelHCSeries.series {p q : ℕ} (h : SiegelHCSeries p q) : SiegelSeriesInputs p q := by
  intro α β ha hb i
  obtain ⟨X,hX,he,hr⟩ := h α β ha hb i
  let K := compactUnitaryFactorCoordinates p q
  let γ := quaternionicSiegelUnitaryConjugation p q α β ha hb i
  let F := X.context K γ
  let C := siegelMatrixCoordinates p q α β ha hb i F rfl
  have hR := C.realizes_of_lowest_series hX
  exact ⟨F,rfl,X.standard K γ C rfl hR,
    SiegelPrincipalQuotients.relative α β ha hb i F rfl
      (FineLanglandsQuotients.principal α β ha hb i F rfl
        (FineLanglandsQuotients.of_block_maps α β ha hb i F rfl he) hR),hr⟩

theorem firstLevel_quaternionic_of_hc
    (hQuaternionicKS : QuaternionicStandardIntertwinersStatement.{0})
    {p q : ℕ}
    (J : PositiveCartan
      (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))))
    (hunit : SiegelHCSeries p q)
    (hord : OrdinaryCorrespondenceStatement)
    (hgood : ABPTV.GoodRangeSimple (P := originalQuaternionicSymplecticCartanPair p q)
      (quaternionicCompact_isLinearlyReductive p q)) :
    ABPTV.FirstLevelAssertion (quaternionicCompact_isLinearlyReductive p q)
      (originalQuaternionicCompactWeightData p q) J :=
  firstLevel_quaternionic_of_series hQuaternionicKS J hunit.series hord hgood

end ClassicalFPP.SectionFive
