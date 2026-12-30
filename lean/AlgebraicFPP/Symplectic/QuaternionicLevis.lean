import AlgebraicFPP.Symplectic.RealCompact
import AlgebraicFPP.Symplectic.QuaternionicPair
import AlgebraicFPP.ProductCompact

/-! Compact Levi subgroups in the quaternionic symplectic case. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive
open ClassicalFPP.SectionSix

private local instance (p q : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (p q : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q)))

/-- Each of the two compact factors has its original compact real form. -/
def quaternionicFactorRealization (p : ℕ) :
    ABPTV.CompactRealization (quaternionicCompactCoordinateAlgebra p) :=
  ABPTV.CompactRealization.ofRealPoints _ (compactSpace_quaternionicCompactRealPoints p)
    (quaternionicCompactRealPoints_separating p)

def quaternionicProductRealization (p q : ℕ) :
    ABPTV.CompactRealization (quaternionicCompactProductCoordinateAlgebra p q) :=
  (quaternionicFactorRealization p).product (quaternionicFactorRealization q)

theorem quaternionicReductiveLevis (p q : ℕ) :
    ABPTV.ReductiveLevis (originalQuaternionicSymplecticCartanPair p q) :=
  (quaternionicProductRealization p q).reductiveLevis
    (originalQuaternionicSymplecticCartanPair_real p q)

/-- Restriction of the original pair to the compact Levi of a parabolic. -/
instance (priority := 100) quaternionicRestrictedPresentation {p q : ℕ}
    {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) B) :
    Q.ambientPair.Presentation :=
  ABPTV.restrictedPresentation Q (quaternionicReductiveLevis p q Q)

end ClassicalFPP.SectionFive
