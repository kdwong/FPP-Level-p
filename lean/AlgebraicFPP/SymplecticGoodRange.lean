import SharedGK.Modules.Basic
import AlgebraicFPP.ClassicalGoodRange
import AlgebraicFPP.SplitLinearForms
import AlgebraicFPP.QuaternionicLinearForms

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSix

open SectionFour InvariantDifferentials
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

theorem ClassicalGoodRange.split (h : ClassicalGoodRange) (n : ℕ) :
    GoodRangeSimple (P := originalSymplecticCartanPair n)
      (originalCompact_isLinearlyReductive n) :=
  h _ (splitCompactRealization n) (originalSymplecticCartanPair_real n)
    (compactOriginalCoordinate_connected n)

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

theorem ClassicalGoodRange.quaternionic (h : ClassicalGoodRange) (p q : ℕ) :
    GoodRangeSimple (P := originalQuaternionicSymplecticCartanPair p q)
      (quaternionicCompact_isLinearlyReductive p q) :=
  h _ (quaternionicProductRealization p q) (originalQuaternionicSymplecticCartanPair_real p q)
    (quaternionicCompactProductCoordinate_connected p q)

end ClassicalFPP.ABPTV
