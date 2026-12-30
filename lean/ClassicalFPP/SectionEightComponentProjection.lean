import ClassicalFPP.SectionEightComponentCartan

/-! The two projections of a Cartan element under the covering of the selected Levi. -/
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
local notation "L₂" => CompactFactor.block (StarCoordinates.phi C) (Π₁)ᶜ ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "inc" => Q.leviPair.inclusion

namespace StarCoordinates

include V hg ha in
theorem unitary_cartan_projections
    (H : D.h) (X X' : L₀) (Y Y' : L₂)
    (he : X.val + Y.val = H.val.val)
    (he' : X'.val + Y'.val = (C.componentCartan S a H).val.val) :
    X' = X ∧ Y' = 0 := by
  have h₁ : X' = X := by
    apply (C.unitaryLie V S hg a ha).injective
    change C.unitaryLie V S hg a ha X' = C.unitaryLie V S hg a ha X
    rw [C.unitary_restrict_diagonal V S hg a ha X' Y' _ he',
      C.unitary_restrict_diagonal V S hg a ha X Y H he]
    exact congrArg diagonal (funext (C.componentCartan_entry S a ha H))
  have h₂ : Y'.val = (C.componentCartan S a H).val.val - X'.val := by
    rw [← he',add_sub_cancel_left]
  have hs : CompactFactor.Supported (Π₁) (C.phi Y'.val).val := by
    rw [h₂,map_sub]
    intro i j hn
    change (C.phi (C.componentCartan S a H).val.val).val i j -
      (C.phi X'.val).val i j ≠ 0 at hn
    by_cases h : (C.phi X'.val).val i j = 0
    · rw [h,sub_zero] at hn
      exact C.componentCartan_supported S a ha H i j hn
    exact X'.property.1 i j h
  have h₃ : Y'.val ∈ (L₀) := ⟨hs,Y'.property.2⟩
  exact ⟨h₁,Subtype.ext (block_disjoint C.phi (Π₁) Q.grading.val h₃ Y'.property)⟩

end StarCoordinates

end ClassicalFPP.SectionEight
