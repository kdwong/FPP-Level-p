import ClassicalFPP.SectionFiveQuaternionicContentLeviFiniteType
import SharedGK.Modules.Basic
import AlgebraicFPP.FirstLevelRealForm
import AlgebraicFPP.QuaternionicIntegration
import ClassicalFPP.SectionFiveQuaternionicOriginalRealAdjoint
import AlgebraicFPP.Symplectic.QuaternionicKillingNorm

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 960000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra ClassicalLinearRealGroup
variable {G : Type} [CommRing G] [HopfAlgebra ℝ G] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  (H : ClassicalLinearRealGroup G)
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G
open SectionFour SectionSix

open SectionFive
private local instance (priority := 2200) {p q : ℕ} : Algebra.FiniteType ℂ
    (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) :=
  quaternionicCompactProductCoordinate_finiteType
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    (L := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

/-- The quaternionic symplectic assertion descends through the entire
finite central kernel of any connected linear real form. -/
theorem theorem11_of_quaternionic {p q : ℕ} (hn : 0 < p + q)
    (e : 𝔤₀ ≃ₗ⁅ℝ⁆ quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q)))
    (J : PositiveCartan
      (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))))
    (hu : FirstLevelAssertion (quaternionicCompact_isLinearlyReductive p q)
      (originalQuaternionicCompactWeightData p q) J) :
    Theorem11 G H :=
  theorem11_of_real_lie_equivalence e (originalQuaternionicSymplecticCartanPair p q)
    (quaternionicProductRealization p q) (originalQuaternionicSymplecticCartanPair_real p q)
    (quaternionicCompactProductCoordinate_connected p q) (integratesFinite_quaternionic p q hn)
    (originalQuaternionicCompactWeightData p q) J
    (quaternionicCompact_hasKillingNorm p q) hu

end InvariantDifferentials
end ABPTV
end ClassicalFPP
