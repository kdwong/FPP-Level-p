import ClassicalFPP.SectionFourTrivialPrescribedWallModules
import ClassicalFPP.SectionFourTrivialPlaneFineCompactSupport

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}
variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ j, 0 < d j) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d

variable (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
    (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))
    (i : Fin (complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e))).card)

local notation "y" => s.descendingWall i
local notation:max "B" a:arg => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a
local notation:max "restriction" side:arg =>
  prescribedWallOriginalCompactRestriction (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he S s href Z i side

include hd he href in
set_option maxHeartbeats 600000 in
/-- The restriction to the fine compact stabilizer is independent of the
side from which the wall is approached. -/
theorem prescribedWallOriginalCompactRestriction_eq (side : Bool) :
    @Eq ((B y) →ₐc[ℂ] (B x)) (restriction false) (restriction side) := by
  let a := lemma47SplitCompactComplexRestriction y
  have h (target : Bool) : (restriction target).comp a = lemma47SplitCompactComplexRestriction x :=
    prescribedWallOriginalCompactRestriction_ambient (n := n) (m := m) (R := R) (j := j) (b := b)
      e d hd he S s href Z i target
  exact compactRestriction_eq_of_surjective a (lemma47SplitCompactComplexRestriction_surjective y)
    ((h false).trans (h side).symm)

end ClassicalFPP.SectionFour
