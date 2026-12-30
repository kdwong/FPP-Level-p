import ClassicalFPP.SectionFiveQuaternionicContentLeviFiniteType
import AlgebraicFPP.Symplectic.QuaternionicDefinite
import AlgebraicFPP.Symplectic.QuaternionicKillingNorm
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.CompactCase
import ClassicalFPP.SectionFiveQuaternionicOriginalRealAdjoint
import ClassicalFPP.SectionFiveQuaternionicProductConnected

/-! The definite quaternionic cases of Theorem 1.1. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 810000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
private local instance (priority := high) :
    Algebra.FiniteType ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) :=
  quaternionicCompactProductCoordinate_finiteType
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "T" => originalQuaternionicCompactCartan p q
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "Idx" => Fin p ⊕ Fin q
local notation "D" => originalQuaternionicCompactWeightData p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification


/-- The definite signatures need no ordinary-series or unitary
classification assumptions. Only the common good-range result enters. -/
theorem firstLevel_quaternionic_compact
    (h : p = 0 ∨ q = 0) (J : PositiveCartan (G))
    (hi : ABPTV.GoodRangeSimple («P» := originalQuaternionicSymplecticCartanPair p q) (quaternionicCompact_isLinearlyReductive p q)) :
    ABPTV.FirstLevelAssertion (quaternionicCompact_isLinearlyReductive p q) (D) J :=
  ABPTV.compact_firstLevel (D) (quaternionic_definite_compact p q h)
    (quaternionicCompact_isLinearlyReductive p q) J (quaternionicCompact_hasKillingNorm p q)
    (quaternionicProductRealization p q) (originalQuaternionicSymplecticCartanPair_real p q)
    (quaternionicCompactProductCoordinate_connected p q) hi

end ClassicalFPP.SectionFive
