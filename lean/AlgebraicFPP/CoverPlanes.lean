import AlgebraicFPP.LiePlaneFactors

/-! The two coordinate summands of a covered Levi restrict to
the corresponding summands of the compact tangent algebra. -/

noncomputable section
open LieAlgebra Module Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionThree ClassicalFPP.SectionFour ClassicalFPP.SectionFive
open ClassicalFPP.SectionSeven TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 460000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP

variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
  {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  {Z : Representations.{0} P} {J : Representations.{0} P₁} {W : Representations.{0} P₂}

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P₀ : CartanPair A₀ g₀} [P₀.pairCoordinates.Presentation] {D : CompactWeightData P₀}
  {Q : ProperThetaStableParabolic P₀ B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) {η ν : Dual ℂ D.h}

local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
local notation "𝔨₀" => AlgebraicGroupLieAlgebra ℂ (Bprod)

namespace SectionSeven.LeviCover

variable {Γ₀ : PairConjugation Q.leviPair} {Z₀ : Representations.{0} Q.leviPair}
  {a b p q : ℕ} {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {l : Fin p ↪o Fin a} {r : Fin q ↪o Fin b}
  (L : LeviCover Γ₀ γ₁ γ₂ Z₀ J W)
  (h₁ : ∀ e : ℂ ⊗[ℝ] A₁, e * e = e → e = 0 ∨ e = 1)
  (h₂ : ∀ e : ℂ ⊗[ℝ] A₂, e * e = e → e = 0 ∨ e = 1)
  (i₁ : Function.Injective P₁.inclusion) (i₂ : Function.Injective P₂.inclusion)

theorem planes (hL : LiePlaneFactors C L.map.lie e l r) :
    PlaneFactors (A₁ := A₁) (A₂ := A₂) C (L.compactLift C h₁ h₂ i₁ i₂) e l r := by
  apply hL.compact (P₁ := P₁) (P₂ := P₂) i₁ i₂
  intro Y
  exact (L.map.inclusion (L.compactLift C h₁ h₂ i₁ i₂ Y)).trans
    (congrArg Q.leviPair.inclusion (L.compactLift_right C h₁ h₂ i₁ i₂ Y))

end SectionSeven.LeviCover
end ClassicalFPP
