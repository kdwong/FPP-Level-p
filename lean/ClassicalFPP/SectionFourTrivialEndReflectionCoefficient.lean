import ClassicalFPP.SectionFourTrivialEndReflectionGeometry
import ClassicalFPP.SectionFourTrivialPrescribedWallEvaluationCovariance

noncomputable section

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2500

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "A" => compactSymplecticCoordinateAlgebra n

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ p, 0 < d p) (he : Function.Injective d) (q : Fin b)

local notation "x" => lemma47SplitAxis I e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation "P" => lemma47SplitLeviPair x

/-- The reflection in the local standard module acts on its inducing
evaluation with the original parity, on either side of the wall. -/
theorem prescribedEndReflection_relativeEvaluation
    (M : Finset (Fin b)) (s : ComplementaryWallSequence x (M.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (trivialLineMovingGrading
        (M.map (plateauTrivialLineAxis e))) u <
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (trivialLineMovingGrading
        (M.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) x v)
    (i : Fin (complementaryWallTimes x (M.map (plateauTrivialLineAxis e))).card)
    (side : Bool) (a : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates)
    (t : J → ℂ) (v : ℂ) :
    let Z := lemma47SplitInducingCoefficient e d hd he a k hk H
    let V := prescribedWallRelativeStandardModule e d hd he M s href Z i side t v
    let E := prescribedWallRelativeEvaluation e d hd he M s href Z i side t v
    let f := prescribedEndReflection e d hd he q
    let p := f.comp (prescribedWallOriginalCompactRestriction e d hd he M s href Z i side).toAlgHom
    (lemma47SignedWallNativePoint (s.descendingWall i) (toConv p)).val =
      Matrix.diagonal (fun j : Fin n ↦ if j = e (.inr ⟨.inr (.inr q),0⟩) then -1 else 1) ∧
    ∀ z : V.V, E (atPoint p V.coaction z) = (-1 : ℂ) ^ (a - 1) • E z := by
  intro Z V E f p
  have hcomp := prescribedWallOriginalCompactRestriction_ambient e d hd he M s href Z i side
  constructor
  · change ((originalNativeSymplecticMatrixCoordinates n).points
      (toConv (p.comp (lemma47SplitCompactComplexRestriction (s.descendingWall i)).toAlgHom))).val = _
    have hp : p.comp (lemma47SplitCompactComplexRestriction (s.descendingWall i)).toAlgHom =
        f.comp (lemma47SplitCompactComplexRestriction x).toAlgHom := by
      change (f.comp (prescribedWallOriginalCompactRestriction e d hd he M s href Z i side).toAlgHom).comp
        (lemma47SplitCompactComplexRestriction (s.descendingWall i)).toAlgHom = _
      rw [AlgHom.comp_assoc, ← BialgHom.comp_toAlgHom, hcomp]
    rw [hp]
    exact prescribedEndReflection_native e d hd he q
  · intro z
    rw [prescribedWallRelativeEvaluation_equivariant e d hd he M s href Z i side t v f z]
    exact prescribedEndReflection_coefficient e d hd he q a k hk H _

end ClassicalFPP.SectionFour
