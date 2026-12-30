import ClassicalFPP.SectionEightUnitaryLie
import ClassicalFPP.SectionEightComponentLabels

/-! The first summand is given by restriction to the positive eigenspace. -/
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

theorem unitary_restrict (X : L₀) (Y : L₂) (Z : 𝔤) (he : X.val + Y.val = Z)
    (i j : Fin m₁) :
    C.unitaryLie V S hg a ha X i j = (C.phi Z).val ((j₀) i) ((j₀) j) := by
  have hi : (j₀) i ∈ (Π₁) :=
    Or.inl ((S.componentAxis_range a _).mp ⟨i,rfl⟩)
  have hz : (C.phi Y.val).val ((j₀) i) ((j₀) j) = 0 := by
    by_contra hn
    exact (Y.property.1 _ _ hn).1 hi
  rw [unitaryLie_apply,← he,map_add]
  change _ = (C.phi X.val).val _ _ + (C.phi Y.val).val _ _
  rw [hz,add_zero]

theorem unitary_restrict_diagonal (X : L₀) (Y : L₂) (H : D.h)
    (he : X.val + Y.val = H.val.val) :
    C.unitaryLie V S hg a ha X = diagonal (fun i ↦ diagonalEntries (C.coords H) ((j₀) i)) := by
  ext i j
  rw [C.unitary_restrict V S hg a ha X Y _ he,C.diag]
  simp only [diagonal_apply,(S.componentAxis_injective a).eq_iff]

theorem unitary_restrict_top (X : L₀) (Y : L₂) (H : D.h)
    (he : X.val + Y.val = H.val.val) (i : Fin p₀) :
    C.unitaryLie V S hg a ha X (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl i)) =
      C.basis ((t₀) i) H := by
  rw [C.unitary_restrict_diagonal V S hg a ha X Y H he,diagonal_apply_eq,S.componentAxis_top,
    C.basis_apply]
  rfl

theorem unitary_restrict_bottom (X : L₀) (Y : L₂) (H : D.h)
    (he : X.val + Y.val = H.val.val) (j : Fin q₀) :
    C.unitaryLie V S hg a ha X (finSumFinEquiv (.inr j)) (finSumFinEquiv (.inr j)) =
      -C.basis ((b₀) j) H := by
  rw [C.unitary_restrict_diagonal V S hg a ha X Y H he,diagonal_apply_eq,S.componentAxis_bottom,
    C.basis_apply]
  rfl

end StarCoordinates

end ClassicalFPP.SectionEight
