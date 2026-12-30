import AlgebraicFPP.Symplectic.SignatureClassification
import AlgebraicFPP.Symplectic.QuaternionicFamily
import AlgebraicFPP.Symplectic.UnitaryChangedStandard
import AlgebraicFPP.Symplectic.UnitaryRealCoordinates
import AlgebraicFPP.Symplectic.UnitaryReferenceContext

/-! A single standard unitary realization suffices for the Siegel Levi of
the quaternionic symplectic group, in arbitrary matrix coordinates. -/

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

theorem siegel_classification_of_unitary {p q : ℕ}
    (U : UnitaryClassification p q) : SiegelStandard p q := by
  intro α β ha hb i
  let γ := quaternionicSiegelUnitaryConjugation p q α β ha hb i
  let G := UnitarySignatureContext.reference (compactUnitaryFactorCoordinates p q) γ
  let D := siegelMatrixCoordinates p q α β ha hb i G rfl
  let F := U.family.onCover (U.coordinates.matrixCover D) (PairCharacter.trivialOn _)
  have hγ : F.conjugation = γ := rfl
  have he : siegelMatrixCoordinates p q α β ha hb i F hγ = U.coordinates.changed D :=
    UnitaryMatrixCoordinates.equal_of_compact_lie rfl rfl
  refine ⟨F,hγ,?_⟩
  rw [he]
  exact U.coordinates.changed_standard D U.standard

theorem siegel_standard_of_realizations (hu : UnitaryRealizations) (p q : ℕ) :
    SiegelStandard p q := by
  intro α β ha hb i
  have hn : 0 < p + q := by
    rcases i with i | i
    · have := i.isLt
      omega
    have := i.isLt
    omega
  obtain ⟨U⟩ := hu.at_signature p q hn
  exact siegel_classification_of_unitary U α β ha hb i

/-- The quaternionic first-level assertion using the same family of
standard unitary representations as in the other classical groups. -/
theorem firstLevel_quaternionic_realized
    (hQuaternionicKS : QuaternionicStandardIntertwinersStatement.{0})
    {p q : ℕ}
    (J : PositiveCartan
      (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))))
    (hu : UnitaryRealizations)
    (hord : OrdinaryCorrespondenceStatement)
    (hgood : ABPTV.GoodRangeSimple (P := originalQuaternionicSymplecticCartanPair p q)
      (quaternionicCompact_isLinearlyReductive p q)) :
    ABPTV.FirstLevelAssertion (quaternionicCompact_isLinearlyReductive p q)
      (originalQuaternionicCompactWeightData p q) J :=
  firstLevel_quaternionic_of_standard hQuaternionicKS J
    (siegel_standard_of_realizations hu p q) hord hgood

end ClassicalFPP.SectionFive
