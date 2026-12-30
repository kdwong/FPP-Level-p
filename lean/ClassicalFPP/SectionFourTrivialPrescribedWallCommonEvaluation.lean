import ClassicalFPP.SectionFourTrivialPrescribedWallCompactRestriction
import ClassicalFPP.SectionFourTrivialPrescribedWallEvaluationCovariance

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
/-- The two wall evaluations intertwine the action through the same
inclusion of the fine compact stabilizer. -/
theorem prescribedWallRelativeEvaluation_common_equivariant
    (side : Bool) (t : Lemma47SplitBlock R j b → ℂ) (v : ℂ) :
    let V := prescribedWallRelativeStandardModule e d hd he S s href Z i side t v
    let η := prescribedWallRelativeEvaluation e d hd he S s href Z i side t v
    ∀ (q : (B x) →ₐ[ℂ] ℂ) (u : V.V),
      η (atPoint (q.comp (restriction false).toAlgHom) V.coaction u) =
        atPoint q Z.coaction (η u) := by
  intro V η q u
  have h : restriction false = restriction side :=
    prescribedWallOriginalCompactRestriction_eq e d hd he S s href Z i side
  rw [h]
  exact prescribedWallRelativeEvaluation_equivariant (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he S s href Z i side t v q u

end ClassicalFPP.SectionFour
