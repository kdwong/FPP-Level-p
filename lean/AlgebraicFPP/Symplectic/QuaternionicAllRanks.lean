import AlgebraicFPP.Symplectic.QuaternionicZero
import AlgebraicFPP.Symplectic.QuaternionicCompactCase
import AlgebraicFPP.Symplectic.SiegelUniformUnitary

/-! Theorem 1.1 for the quaternionic symplectic groups in every signature. -/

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

/-- The zero Lie algebra requires no additional hypothesis. A nonzero
definite group uses only good-range irreducibility. The ordinary series,
the intertwining operators and the unitary family enter for indefinite
signature. -/
theorem firstLevel_quaternionic_all (p q : ℕ)
    (J : PositiveCartan
      (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))))
    (hQuaternionicKS : 0 < p → 0 < q → QuaternionicStandardIntertwinersStatement.{0})
    (hunit : 0 < p → 0 < q → Nonempty (UnitaryClassification p q))
    (hord : 0 < p → 0 < q → OrdinaryCorrespondenceStatement)
    (hgood : 0 < p + q → ABPTV.GoodRangeSimple
      (P := originalQuaternionicSymplecticCartanPair p q) (quaternionicCompact_isLinearlyReductive p q)) :
    ABPTV.FirstLevelAssertion (quaternionicCompact_isLinearlyReductive p q)
      (originalQuaternionicCompactWeightData p q) J := by
  by_cases hn : 0 < p + q
  · by_cases hd : p = 0 ∨ q = 0
    · exact firstLevel_quaternionic_compact p q hd J (hgood hn)
    have hp : 0 < p := by omega
    have hq : 0 < q := by omega
    obtain ⟨U⟩ := hunit hp hq
    exact firstLevel_quaternionic_of_standard (hQuaternionicKS hp hq) J
      (siegel_classification_of_unitary U) (hord hp hq) (hgood hn)
  · have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst p
    subst q
    exact firstLevel_quaternionic_zero J

end ClassicalFPP.SectionFive
