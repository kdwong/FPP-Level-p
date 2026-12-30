import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitSignedRestriction
import ClassicalFPP.SectionFourContentLevelProductAxes
import ClassicalFPP.SectionFourOriginalEigenCoordinates
import ClassicalFPP.SectionFourOriginalCompactWeightData

/-! The compact diagonal axes of a signed unitary block. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1660000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


namespace LevelRefinement

variable {n : ℕ} (s : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "e" => contentLocalProductAxes s a ha
local notation "ι" => fun i : Fin m ↦ (e).symm (.inl i)

def splitRowAxis (i : Fin m) : originalNativeCompactCartan n :=
  (compactFactorSigns p q i : ℂ) • originalNativeCompactCartanBasis n ((ι) i)

theorem splitRowAxis_at (j : Fin p ⊕ Fin q) :
    splitRowAxis s a ha (finSumFinEquiv j) =
      (compactFactorSigns p q (finSumFinEquiv j) : ℂ) •
        originalNativeCompactCartanBasis n (signedLevelIndex s a ha j) := by
  unfold splitRowAxis
  dsimp only
  rw [contentLocalProductAxes_inl] <;> rfl

end LevelRefinement
end ClassicalFPP.SectionFour
