import ClassicalFPP.SectionEightUnitaryIndices
import ClassicalFPP.SectionEightResidualCut

/-! The algebraic compact summand on a positive component. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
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
local notation "z₁" => (fun i ↦ (Sites.unitaryGrade S i : ℂ))
local notation "m₁" => (p₀ + q₀)
local notation "Π₁" => Sites.componentSupport S a
local notation "D₀" => diagonalEntries (z₁)

namespace StarCoordinates

include hg in
theorem unitary_diagonal :
    (C.phi Q.grading.val).val = diagonal (D₀) := by
  rw [← V.grading_eq,V.include_eq,hg,C.diag,diagonalElement,C.coords.apply_symm_apply]

/-- The compact real form need only preserve the sum of the two
opposite eigenspaces, not the individual complex eigenspaces. -/
def unitaryCut [Nontrivial (Fin n)] : OrthogonalCut Q C.phi (Π₁) := by
  have hn : 1 < n := by
    simpa only [Fintype.card_fin] using
      (Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial (Fin n)))
  refine C.gradedCut hD Q (by omega) (Π₁) ?_ (D₀) (C.unitary_diagonal V S hg) ?_
  · intro i
    change (D₀ (opposite i) = (a : ℂ) ∨ D₀ (opposite i) = -(a : ℂ)) ↔
      (D₀ i = (a : ℂ) ∨ D₀ i = -(a : ℂ))
    rw [entries_opposite,neg_inj,neg_eq_iff_eq_neg,or_comm]
  intro i k he
  change (D₀ i = (a : ℂ) ∨ D₀ i = -(a : ℂ)) ↔
    (D₀ k = (a : ℂ) ∨ D₀ k = -(a : ℂ))
  rw [he]

end StarCoordinates

end ClassicalFPP.SectionEight
