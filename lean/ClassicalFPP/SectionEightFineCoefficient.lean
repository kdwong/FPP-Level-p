import ClassicalFPP.SectionEightFineCharacter
import AlgebraicFPP.Symplectic.CompactLeviCoefficient

/-! Matrix coefficients on the two compact parts of each content space. -/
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
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.signedContent)
local notation "j₀" => Sites.fineAxis S
local notation "D₀" => Sites.fineEigen S
local notation "S₀" => Sites.fineSign S
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "ι₀" => LieSubalgebra.inclusion Q.cartan_le_levi
namespace StarCoordinates
open PolarRestriction
local notation "M₁" => StarCoordinates.fineRealization C V S hg
local notation "a₁" => StarCoordinates.fineBasis C V S
local notation "e₁" => StarCoordinates.fineCompact C S
local notation "s₁" => (fun i ↦ side ((j₀) i))
variable (ξ : Module.Dual ℂ D.h)
local notation "W₁" => (fun i ↦ ξ ((e₁) i))

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

theorem fine_coefficient (X : Representations.{0} Q.leviPair) (τ : LeviCompactType F)
    (ho : τ.Occurs X.coaction) (hθ : V.IsLeviHighestWeight τ ξ)
    (hw : ∀ i k, S.content i = S.content k → (s₁) i = (s₁) k → (W₁) i = (W₁) k) :
    ∃ (v : X.V) (r : X.V →ₗ[ℂ] (Fin τ.dim → ℂ)), r v ≠ 0 ∧
      (∀ i, ScalarOn X.action v r ((ι₀) ((a₁) i)) ((W₁) i)) ∧
      (∀ i k, i ≠ k → S.content i = S.content k → (s₁) i = (s₁) k →
        ∀ Y, (M₁).matrix Y = Matrix.single i k 1 → ScalarOn X.action v r Y 0) := by
  obtain ⟨v,r,hn,hd,hf⟩ := V.compact_levi_coefficient X τ ξ ho hθ
    (C.fineCharacter V S hg ξ) (C.fineCharacter_lie V S hg ξ hw)
    (C.fineCharacter_cartan V S hg ξ)
  refine ⟨v,r,hn,fun i ↦ hd ((e₁) i),?_⟩
  intro i k hik h hs Y hY
  apply hf Y (C.fine_unit_compact V S hg i k h hs Y hY)
  change weightedTrace (W₁) ((M₁).matrix Y) = 0
  rw [hY,weightedTrace_single,if_neg hik]

end StarCoordinates

end ClassicalFPP.SectionEight
