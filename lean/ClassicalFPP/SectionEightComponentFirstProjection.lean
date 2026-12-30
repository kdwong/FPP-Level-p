import ClassicalFPP.SectionEightComponentProjection
import ClassicalFPP.SectionEightComponentReal
import AlgebraicFPP.ExteriorProjection

/-! The first compact projection of the selected lowest weight. -/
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
open RationalComodule
variable {A₁ A₂ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ F
local notation "𝔨₀" => AlgebraicGroupLieAlgebra ℂ (Bprod)
local notation "𝔨₁" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁)
local notation "𝔨₂" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₂)
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)
local notation "pr₂" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₂)
  (B := Bprod) (productCoordinateInr A₁ A₂)

include hg ha in
theorem component_projection (L : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀)
    (X : 𝔨₁ →ₗ⁅ℂ⁆ (L₀)) (Y : 𝔨₂ →ₗ⁅ℂ⁆ (L₂))
    (hd : ∀ Z, (X (pr₁ (L Z))).val + (Y (pr₂ (L Z))).val = Q.ambientPair.inclusion Z)
    (hx : Function.Injective X) (hy : Function.Injective Y)
    (ξ : Module.Dual ℂ D.h) (he : ξ + 2 • V.leviRhoCompact =
      C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact))
    (u : ℝ) (w : UnitaryWeight p₀ q₀) (hw : w = C.componentWeight S a ξ u) :
    FirstProjection V L ξ (C.componentDual S a w + C.componentTwist S a u) := by
  have h (H : D.h) : (X (pr₁ (L (V.tangent H)))).val + (Y (pr₂ (L (V.tangent H)))).val =
      H.val.val := (hd _).trans
      ((show (Q.leviPair.inclusion (V.tangent H)).val = Q.ambientPair.inclusion (V.tangent H)
         from DFunLike.congr_fun Q.levi_inclusion _).symm.trans (V.tangent_eq H))
  intro H
  obtain ⟨h₁,h₂⟩ := C.unitary_cartan_projections V S hg a ha H _ _ _ _
    (h H) (h (C.componentCartan S a H))
  refine ⟨C.componentCartan S a H,hx h₁,hy ?_,C.component_lowest_eval V S hg a ha ξ he u w hw H⟩
  exact h₂.trans (map_zero Y).symm

end StarCoordinates

end ClassicalFPP.SectionEight
