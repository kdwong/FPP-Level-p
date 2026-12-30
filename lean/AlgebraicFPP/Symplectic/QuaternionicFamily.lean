import ClassicalFPP.SectionFiveQuaternionicContentLeviFiniteType
import AlgebraicFPP.Symplectic.CanonicalRange
import AlgebraicFPP.Symplectic.NativeForm
import AlgebraicFPP.Symplectic.ChamberAlignment
import AlgebraicFPP.Main
import AlgebraicFPP.ChamberParameter
import ClassicalFPP.SectionFiveOriginalConclusion

/-! The first noncompact level for the quaternionic symplectic pair. -/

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

scoped instance (priority := high) quaternionicCompactProductFinite (p q : ℕ) :
    Algebra.FiniteType ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) :=
  quaternionicCompactProductCoordinate_finiteType

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    (L := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

/-- The first-level assertion for the quaternionic symplectic pair in all
ranks. Neither an ordering of the compact rows nor a choice of lowest
compact type is required. -/
theorem firstLevel_quaternionic_of_standard
    (hQuaternionicKS : QuaternionicStandardIntertwinersStatement.{0})
    {p q : ℕ}
    (J : PositiveCartan
      (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))))
    (hunit : SiegelStandard p q)
    (hord : OrdinaryCorrespondenceStatement)
    (hgood : ABPTV.GoodRangeSimple (P := originalQuaternionicSymplecticCartanPair p q)
      (quaternionicCompact_isLinearlyReductive p q)) :
    ABPTV.FirstLevelAssertion (quaternionicCompact_isLinearlyReductive p q)
      (originalQuaternionicCompactWeightData p q) J := by
  intro X b Λ hs hb hχ hno hout
  let H := ABPTV.realInvariantForm (quaternionicSymplecticPresentation p q) X hb
  have hH : H.Nondegenerate := hb.2.2
  have hi := (ABPTV.simple_iff_irreducible (quaternionicSymplecticPresentation p q) X).mp hs
  obtain ⟨α,β,μ,hα,hβ,hlow,hμ⟩ := exists_lowest_rows (p := p) (q := q) X hi
  obtain ⟨c⟩ := PositiveCartan.chamber_conjugacy J
    (quaternionicContentCompatiblePositiveCartan α β hα hβ)
  exact original_sectionFiveConclusion (hQuaternionicKS := hQuaternionicKS) α β hα hβ X μ hi hlow hμ hunit
    hord H hH (c.parameter Λ) (by rw [c.character]; exact hχ)
    hno ((c.outside_iff Λ).mpr hout) hgood

/-- The formulation with the separately prescribed Siegel input. -/
theorem firstLevel_quaternionic
    (hQuaternionicKS : QuaternionicStandardIntertwinersStatement.{0})
    {p q : ℕ}
    (J : PositiveCartan
      (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))))
    (hunit : SiegelUnitaryInputs p q)
    (hord : OrdinaryCorrespondenceStatement)
    (hgood : ABPTV.GoodRangeSimple (P := originalQuaternionicSymplecticCartanPair p q)
      (quaternionicCompact_isLinearlyReductive p q)) :
    ABPTV.FirstLevelAssertion (quaternionicCompact_isLinearlyReductive p q)
      (originalQuaternionicCompactWeightData p q) J :=
  firstLevel_quaternionic_of_standard hQuaternionicKS J hunit.standard hord hgood

end ClassicalFPP.SectionFive
