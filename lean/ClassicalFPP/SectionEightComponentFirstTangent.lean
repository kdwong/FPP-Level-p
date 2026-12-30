import ClassicalFPP.SectionEightComponentExterior
import AlgebraicFPP.ExteriorCartanLift

/-! Projection of the given highest compact type along the differential of the Levi covering. -/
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
open SectionSeven
variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]
  {g₁ g₂ : Type} [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  {M : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [M.Presentation]
  {N : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [N.Presentation]
  {γ₁ : PairConjugation M} {γ₂ : PairConjugation N} {Γ : PairConjugation Q.leviPair}
  {Y : Representations.{0} M} {W : Representations.{0} N} {Z : Representations.{0} Q.leviPair}
  (L : LeviCover Γ γ₁ γ₂ Z Y W)
  (k₁ : SectionFive.CompactRealization γ₁) (k₂ : SectionFive.CompactRealization γ₂)
  (hc₁ : ∀ x : ℂ ⊗[ℝ] A₁, x*x = x → x = 0 ∨ x = 1)
  (hc₂ : ∀ x : ℂ ⊗[ℝ] A₂, x*x = x → x = 0 ∨ x = 1)
  (hi₁ : Function.Injective M.inclusion) (hi₂ : Function.Injective N.inclusion)

include hg ha k₁ k₂ hc₁ hc₂ hi₁ hi₂ in
/-- The first compact summand of an exterior type on the covering Levi. -/
theorem component_first_tangent (e : g₁ ≃ₗ⁅ℂ⁆ (L₀)) (f : g₂ ≃ₗ⁅ℂ⁆ (L₂))
    (hl : ∀ x y, (L.map.lie (x,y)).val = (e x).val + (f y).val)
    (θ : LeviCompactType F) (ξ : Module.Dual ℂ D.h)
    (ho : θ.Occurs Z.coaction) (hθ : V.IsLeviHighestWeight θ ξ)
    (he : ξ + 2 • V.leviRhoCompact =
      C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact))
    (u : ℝ) (w : UnitaryWeight p₀ q₀) (hw : w = C.componentWeight S a ξ u) :
    ∃ (τ₁ : CompactType A₁) (τ₂ : CompactType A₂)
      (E : ExteriorCartan V L.map.coordinates τ₂
        (ξ - (C.componentDual S a w + C.componentTwist S a u))),
      τ₁.Occurs Y.coaction ∧
      (∀ z, E.lift z = L.compactLift V hc₁ hc₂ hi₁ hi₂ z) ∧
      V.TangentHighest ((compactAction τ₁).comp ((pr₁).comp (L.compactLift V hc₁ hc₂ hi₁ hi₂)))
        (C.componentDual S a w + C.componentTwist S a u) := by
  let R := L.compactLift V hc₁ hc₂ hi₁ hi₂
  obtain ⟨τ₁,τ₂,hprod,h₁,_,E,_⟩ :=
    C.component_exterior V S hg a ha L k₁ k₂ hc₁ hc₂ hi₁ hi₂ e f hl θ ξ ho hθ he u w hw
  have hE : ∀ z, E.lift z = R z := L.exterior_lift V hc₁ hc₂ hi₁ hi₂ E
  refine ⟨τ₁,τ₂,E,h₁,hE,?_⟩
  let ν := C.componentDual S a w + C.componentTwist S a u
  exact ExteriorCartan.first_tangent (η := ξ) (ν := ν) V R L.map.injective θ hθ
      (τ := τ₁) (σ := τ₂) hprod E hE

end StarCoordinates

end ClassicalFPP.SectionEight
