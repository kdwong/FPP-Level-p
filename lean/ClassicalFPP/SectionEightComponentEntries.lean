import ClassicalFPP.SectionEightRefinedEntries
import ClassicalFPP.SectionEightUnitaryLie
import ClassicalFPP.SectionEightSplitCentralizer
import AlgebraicFPP.PairedGradingSupport

/-! Graded entries on the two orthogonal summands. -/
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
open DiagonalChamber
local notation "L₂" => CompactFactor.block (StarCoordinates.phi C) (Π₁)ᶜ ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "v" => DiagonalChamber.entry (Sites.componentGrade S a)
local notation "f₁" => StarCoordinates.unitaryLie C V S hg a ha

theorem component_entries (p : ℝ → Prop) (X : L₀) (Y : L₂) :
    (∀ i j, p ((v) i - (v) j) → C.defining (X.val + Y.val) i j = 0) ↔
      (∀ i j, p ((v) ((j₀) i) - (v) ((j₀) j)) → (f₁) X i j = 0) ∧ (p 0 → Y = 0) := by
  have h := (S.componentLevel a ha).refined_support_iff (v) (entry_opp _) p
    (S.complement_entry a) (C.phi X.val) (C.phi Y.val).val X.property.1 Y.property.1
    ((centralizer_coordinates C.phi Q.grading.val (D₀)
      (C.unitary_diagonal V S hg) X.val).mp X.property.2)
    ((centralizer_coordinates C.phi Q.grading.val (D₀)
      (C.unitary_diagonal V S hg) Y.val).mp Y.property.2)
  have hz : (C.phi Y.val).val = 0 ↔ Y = 0 := by
    constructor
    · intro he
      apply Subtype.ext
      apply C.defining_injective
      rw [show (0 : L₂).val = (0 : 𝔤) from rfl,map_zero]
      exact he
    intro he
    rw [he,show (0 : L₂).val = (0 : 𝔤) from rfl,map_zero]
    rfl
  rw [hz] at h
  rw [map_add]
  exact h

theorem component_diagonal {F' : Type} [CommRing F'] [HopfAlgebra ℂ F']
    {Q' : ProperThetaStableParabolic P F'} (U : BottomLayerCartan D Q')
    (hu : U.compactGrading = C.diagonalElement (S.componentGrade a)) :
    C.defining Q'.grading.val = diagonal (fun i ↦ ((v) i : ℂ)) := by
  change (C.phi Q'.grading.val).val = _
  rw [← U.grading_eq,U.include_eq,hu,C.diag,diagonalElement,C.coords.apply_symm_apply]
  exact congrArg diagonal (funext (entry_cast _))

end StarCoordinates

end ClassicalFPP.SectionEight
