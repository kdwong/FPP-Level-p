import ClassicalFPP.SectionEightUnitaryLie
import ClassicalFPP.UnitaryMatrixCoordinates

/-! The real form and the Cartan involution on the positive eigenspace of a pair of opposite levels. -/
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
local notation "y₁" => (fun i : Fin p₀ ↦ (finSumFinEquiv (Sum.inl i : Fin p₀ ⊕ Fin q₀)))
local notation "y₂" => (fun j : Fin q₀ ↦ (finSumFinEquiv (Sum.inr j : Fin p₀ ⊕ Fin q₀)))
local notation "θ" => complexificationLieEquiv (CartanPair.theta P)
local notation "f₁" => StarCoordinates.unitaryLie C V S hg a ha

namespace Sites

theorem component_signature :
    unitarySignatureMatrix p₀ q₀ = diagonal (fun i ↦ rowSign (side ((j₀) i))) := by
  ext i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin p₀ ⊕ Fin q₀ ≃ Fin m₁).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin p₀ ⊕ Fin q₀ ≃ Fin m₁).surjective j
  cases i <;> cases j <;>
    simp only [diagonal_apply,(finSumFinEquiv : Fin p₀ ⊕ Fin q₀ ≃ Fin m₁).injective.eq_iff,S.componentAxis_top,S.componentAxis_bottom] <;>
    simp [side,rowSign,unitarySignatureMatrix,
      unitaryBlockDiagonal,fromBlocks,one_apply,neg_apply,diagonal_apply] <;>
    (try split) <;> norm_num <;> simp_all

theorem component_fixed (X : Matrix (Fin p₀) (Fin p₀) ℂ)
    (Y : Matrix (Fin q₀) (Fin q₀) ℂ) :
    matrixTheta (fun i ↦ side ((j₀) i)) (unitaryBlockDiagonal X Y) = unitaryBlockDiagonal X Y := by
  apply (matrixTheta_eq_self_iff _ _).mpr
  intro i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin p₀ ⊕ Fin q₀ ≃ Fin m₁).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin p₀ ⊕ Fin q₀ ≃ Fin m₁).surjective j
  cases i <;> cases j <;>
    simp only [S.componentAxis_top,S.componentAxis_bottom] <;>
    simp [side,unitaryBlockDiagonal,fromBlocks]

end Sites

namespace StarCoordinates

/-- The conjugation of the real form in the given isotropic basis. -/
def IsRealMatrix : Prop :=
  ∀ z, (C.phi (σ z)).val = -matrixTheta side ((C.phi z).val.conjTranspose)

theorem component_real_form (hc : C.IsRealMatrix) (x y : L₀) (he : y.val = σ x.val) :
    (f₁) y = -(unitarySignatureMatrix p₀ q₀ * ((f₁) x).conjTranspose *
      unitarySignatureMatrix p₀ q₀) := by
  rw [S.component_signature a]
  ext i j
  rw [unitaryLie_apply,he,hc,neg_apply,neg_apply,mul_diagonal,diagonal_mul,
    conjTranspose_apply,unitaryLie_apply]
  change (-(rowSign _ * rowSign _ * star ((C.phi x.val).val ((j₀) j) ((j₀) i)))) = _
  ring

theorem component_theta (x y : L₀) (he : y.val = θ x.val) :
    (f₁) y = matrixTheta (fun i ↦ side ((j₀) i)) ((f₁) x) := by
  ext i j
  rw [unitaryLie_apply,he,C.theta]
  rfl

end StarCoordinates

end ClassicalFPP.SectionEight
