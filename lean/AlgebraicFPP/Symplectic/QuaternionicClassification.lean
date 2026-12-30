import AlgebraicFPP.Symplectic.QuaternionicFamily
import AlgebraicFPP.Symplectic.SiegelDuality

/-! The quaternionic symplectic family with the conjugate-module rule. -/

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

/-- The Siegel unitary hypotheses need only identify the conjugate module.
The comparison of the diagonal values is a consequence. -/
theorem firstLevel_quaternionic_of_classification
    (hQuaternionicKS : QuaternionicStandardIntertwinersStatement.{0})
    {p q : ℕ}
    (J : PositiveCartan
      (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))))
    (hunit : SiegelConjugateInputs p q)
    (hord : OrdinaryCorrespondenceStatement)
    (hgood : ABPTV.GoodRangeSimple (P := originalQuaternionicSymplecticCartanPair p q)
      (quaternionicCompact_isLinearlyReductive p q)) :
    ABPTV.FirstLevelAssertion (quaternionicCompact_isLinearlyReductive p q)
      (originalQuaternionicCompactWeightData p q) J :=
  firstLevel_quaternionic hQuaternionicKS J hunit.unitaryInputs hord hgood

end ClassicalFPP.SectionFive
