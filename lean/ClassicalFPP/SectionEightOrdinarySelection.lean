import ClassicalFPP.SectionEightOrdinaryPacket
import ClassicalFPP.SectionEightComponentOrdinarySelection

/-! Ordinary unitary comparison implies selection on the given cover for every positive component. -/
noncomputable section
open Langlands.HarishChandra Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n)
open SectionFour SectionSeven ABPTV RationalComodule

namespace StarCoordinates
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} [Q.ambientPair.Presentation] (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "Π₁" => Sites.componentSupport S a
local notation "L₀" => CompactFactor.block (StarCoordinates.phi C) (Π₁) ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "L₂" => CompactFactor.block (StarCoordinates.phi C) (Π₁)ᶜ ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "U₁" => CompactFactor.summandTangents Q (StarCoordinates.phi C) (Π₁)
local notation "U₂" => CompactFactor.summandTangents Q (StarCoordinates.phi C) (Π₁)ᶜ
local notation "A₁" => CompactFactor.coordinate (U₁)
local notation "A₂" => CompactFactor.coordinate (U₂)

variable [Nontrivial (Fin n)] [P.pairCoordinates.Presentation]
  (hD : D.HasKillingNorm) (K : CompactRealization A)
  (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
  (p : DefiningProjection P C.phi) (hr : C.IsRealMatrix)

include hD K hk p hr in
theorem selects_of_ordinary_summand (Z : Representations.{0} Q.leviPair)
    (u : ℝ) (B : UnitaryBlockDatum p₀ q₀) (hB : B.IsValid)
    (h : OrdinaryUnitarySummand (C.unitaryLie V S hg a ha)
      (C.componentInclusion (Q := Q) S a) Z u B hB) :
    C.SelectsComponent V S hg a ha Z u B hB := by
  intro M R₁ γ₁ N R₂ γ₂ Y W L h₁ _ hY _ _ _ hl hi _ hσ
  have hj (x : L₀) : L.map.lie (x,0) = C.componentInclusion (Q := Q) S a x := by
    apply Subtype.ext
    rw [hl]
    exact add_zero _
  exact C.component_ordinary_selection hD V S hg a ha K hk p hr M hi γ₁ hσ h₁ Y hY
    u B hB (h.comparison L hj)

include hD K hk p hr in
theorem packet_selection_of_ordinary (h : C.OrdinaryPacketComparison) :
    C.UnitaryPacketSelection := by
  unfold UnitaryPacketSelection UnitaryPacketRule
  intro m hm hp F' F i j k l Q' R' Q R U V N
  dsimp only
  intro hf hg T Z φ θ ξ hT hφ hreal hZ hi hc hb h₀ hξ a ha w hw B hB hwt hch
  have hs := h (m := m) (hm := hm) (hp := hp) U V N hf hg T Z φ θ ξ
    hT hφ hreal hZ hi hc hb h₀ hξ a ha w hw B hB hwt hch
  exact C.selects_of_ordinary_summand V (Sites.ofWeight m hm hp) hg a ha hD K hk p hr
    Z _ B hB hs

end StarCoordinates

end ClassicalFPP.SectionEight
