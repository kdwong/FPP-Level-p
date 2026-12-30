import AlgebraicFPP.Symplectic.SiegelUniformUnitary
import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.QuaternionicFamily
import AlgebraicFPP.QuaternionicLinearForms
import AlgebraicFPP.TheoremCartanChoice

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

open ABPTV.InvariantDifferentials
variable {G : Type} [CommRing G] [HopfAlgebra ℝ G] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  (H : ClassicalLinearRealGroup G)

/-- The quaternionic symplectic case of Theorem 1.1 for every
connected linear real form, with the hypotheses of the quaternionic
first-level theorem. -/
theorem theorem11_quaternionic
    (hQuaternionicKS : QuaternionicStandardIntertwinersStatement.{0})
    {p q : ℕ}
    (hn : 0 < p + q)
    (e : AlgebraicGroupLieAlgebra ℝ G ≃ₗ⁅ℝ⁆
      quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q)))
    (hu : UnitaryRealizations)
    (hord : OrdinaryCorrespondenceStatement)
    (hgood : ABPTV.GoodRangeSimple (P := originalQuaternionicSymplecticCartanPair p q)
      (quaternionicCompact_isLinearlyReductive p q)) :
    ABPTV.Theorem11 G H :=
  theorem11_of_cartan_choices H e fun J ↦ theorem11_of_quaternionic H hn e J
    (firstLevel_quaternionic_realized hQuaternionicKS J hu hord hgood)

end ClassicalFPP.SectionFive
