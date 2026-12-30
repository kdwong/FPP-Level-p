import ClassicalFPP.SectionEightUnitaryCut
import ClassicalFPP.PairedLevelEquiv

/-! The general linear coordinates of a nonzero component. -/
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
local notation "L₀" => CompactFactor.block (StarCoordinates.phi C) (Π₁) ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "j₀" => Sites.componentAxis S a

namespace StarCoordinates

def unitaryLie : (L₀) ≃ₗ⁅ℂ⁆ Matrix (Fin m₁) (Fin m₁) ℂ :=
  (S.componentLevel a ha).equiv C.phi Q.grading.val (C.unitary_diagonal V S hg)

theorem unitaryLie_apply (X : L₀) (i j : Fin m₁) :
    C.unitaryLie V S hg a ha X i j = (C.phi X.val).val ((j₀) i) ((j₀) j) := rfl

theorem unitaryLie_top (X : L₀) (i j : Fin p₀) :
    C.unitaryLie V S hg a ha X (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) =
      (C.phi X.val).val (.inl ((t₀) i)) (.inl ((t₀) j)) := by
  rw [unitaryLie_apply,S.componentAxis_top,S.componentAxis_top]

theorem unitaryLie_bottom (X : L₀) (i j : Fin q₀) :
    C.unitaryLie V S hg a ha X (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j)) =
      -(C.phi X.val).val (.inl ((b₀) j)) (.inl ((b₀) i)) := by
  rw [unitaryLie_apply,S.componentAxis_bottom,S.componentAxis_bottom]
  exact (mem_orthogonalPairingLieAlgebra_iff (opp) opposite_twice _).mp
    (C.phi X.val).property (.inl ((b₀) j)) (.inl ((b₀) i))

end StarCoordinates

end ClassicalFPP.SectionEight
