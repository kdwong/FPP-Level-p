import ClassicalFPP.SectionEightUnitarySites
import ClassicalFPP.SectionEightLeviCompactSum

/-! The compact half-sums on both ordered unitary rows. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
open SectionFour
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "t₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "b₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a


namespace StarCoordinates

include hg in
theorem unitary_compact_level (k : Fin p₀) :
    C.basis.repr (2 • V.leviRhoCompact) ((t₀) k) = (p₀ : ℂ) - 1 - 2 * k.val := by
  apply C.compact_level_coefficient V (t₀) (t₀).strictMono k
  intro j
  rw [hg,C.diagonalElement_apply,C.diagonalElement_apply,
    contentLevelIndex_level S.unitaryGrade a k,Complex.ofReal_inj,S.top_level a]

include hg in
theorem bottom_compact_level (j : Fin q₀) :
    C.basis.repr (2 • V.leviRhoCompact) ((b₀) j) = -((q₀ : ℂ) - 1 - 2 * j.val) := by
  rw [contentNegativeLevelIndex,C.unitary_compact_level V S hg (-a),Fin.val_rev]
  have hj : j.val + 1 ≤ (q₀) := j.isLt
  rw [Nat.cast_sub hj]
  push_cast
  ring

end StarCoordinates

end ClassicalFPP.SectionEight
