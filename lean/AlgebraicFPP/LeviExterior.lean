import AlgebraicFPP.CompactProductConnected
import AlgebraicFPP.ExteriorProjection
import AlgebraicFPP.LeviCompactFactors

/-! The complementary factor is recovered from the selected
Levi compact type. No choice of a complementary module vector
or a highest weight is required. -/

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

variable (L : LeviCover Γ γ₁ γ₂ Z J W)
  (h₁ : ∀ e : ℂ ⊗[ℝ] A₁, e * e = e → e = 0 ∨ e = 1)
  (h₂ : ∀ e : ℂ ⊗[ℝ] A₂, e * e = e → e = 0 ∨ e = 1)
  (i₁ : Function.Injective P₁.inclusion) (i₂ : Function.Injective P₂.inclusion)

/-- The inverse of the differential on the product covering. -/
def compactLift (C : BottomLayerCartan D Q) (L : LeviCover Γ γ₁ γ₂ Z J W)
    (h₁ : ∀ e : ℂ ⊗[ℝ] A₁, e * e = e → e = 0 ∨ e = 1)
    (h₂ : ∀ e : ℂ ⊗[ℝ] A₂, e * e = e → e = 0 ∨ e = 1)
    (i₁ : Function.Injective P₁.inclusion) (i₂ : Function.Injective P₂.inclusion) :
    𝔨 →ₗ⁅ℂ⁆ 𝔨₀ :=
  (LieEquiv.ofBijective (coordinateTangentMap L.map.coordinates)
    (L.map.tangent_bijective C.leviPoints C.leviConnected
      (product_connected L.map.points h₁ h₂)
      (product_inclusion_injective i₁ i₂))).symm.toLieHom

theorem compactLift_right (Y : 𝔨) :
    coordinateTangentMap L.map.coordinates (L.compactLift C h₁ h₂ i₁ i₂ Y) = Y :=
  (LieEquiv.ofBijective (coordinateTangentMap L.map.coordinates)
    (L.map.tangent_bijective C.leviPoints C.leviConnected
      (product_connected L.map.points h₁ h₂)
      (product_inclusion_injective i₁ i₂))).apply_symm_apply Y

theorem exterior (k : CompactRealization γ₁) (m : CompactRealization γ₂)
    (T : LeviCompactType B) (ho : T.Occurs Z.coaction) (hT : C.IsLeviHighestWeight T η)
    (hp : FirstProjection C (L.compactLift C h₁ h₂ i₁ i₂) η ν) :
    ∃ σ : CompactType A₂, σ.Occurs W.coaction ∧
      ∃ S : ExteriorCartan C L.map.coordinates σ (η - ν),
        ∀ Y, S.lift Y = L.compactLift C h₁ h₂ i₁ i₂ Y := by
  obtain ⟨τ,σ,h,_,hs⟩ := L.compact_factors k m T ho
  exact ⟨σ,hs,ExteriorCartan.from_projection C _ (L.compactLift_right C h₁ h₂ i₁ i₂)
    hp L.map.injective T hT (τ := τ) h⟩

end SectionSeven.LeviCover

namespace SectionThree.LeviProductPresentation

/-- The compact product isomorphism and its contravariant
inverse differential. -/
structure CompactIsomorphism (U V : Type) [CommRing U] [HopfAlgebra ℂ U]
    [CommRing V] [HopfAlgebra ℂ V] where
  coordinates : U →ₐc[ℂ] V
  injective : Function.Injective coordinates
  inverse : AlgebraicGroupLieAlgebra ℂ U →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ V
  right : ∀ Y, coordinateTangentMap coordinates (inverse Y) = Y

def CompactIsomorphism.ofEquiv {V : Type} [CommRing V] [HopfAlgebra ℂ V]
    (E : B ≃ₐc[ℂ] V) : CompactIsomorphism B V :=
  ⟨E.toBialgHom,E.injective,coordinateTangentMap E.symm.toBialgHom,
    coordinateTangentMap_inverse E⟩

def compact (L : LeviProductPresentation Γ γ₁ γ₂ Z J W) : CompactIsomorphism B (Bprod) :=
  CompactIsomorphism.ofEquiv (B := B) (V := Bprod) L.coordinates

abbrev compactLift (L : LeviProductPresentation Γ γ₁ γ₂ Z J W) : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀ :=
  L.compact.inverse

theorem exterior (L : LeviProductPresentation Γ γ₁ γ₂ Z J W)
    (k : CompactRealization γ₁) (m : CompactRealization γ₂)
    (T : LeviCompactType B) (ho : T.Occurs Z.coaction) (hT : C.IsLeviHighestWeight T η)
    (hp : FirstProjection (A₁ := A₁) (A₂ := A₂) C L.compactLift η ν) :
    ∃ σ : CompactType A₂, σ.Occurs W.coaction ∧
      ∃ S : ExteriorCartan (A₁ := A₁) (A₂ := A₂) C L.compact.coordinates σ (η - ν),
        ∀ Y, S.lift Y = L.compactLift Y := by
  obtain ⟨τ,σ,h,_,hs⟩ := L.compact_factors k m T ho
  exact ⟨σ,hs,ExteriorCartan.from_projection (A₁ := A₁) (A₂ := A₂) (B := B)
    (φ := L.compact.coordinates) C L.compact.inverse L.compact.right hp
    L.compact.injective T hT (τ := τ) (σ := σ) h⟩

end SectionThree.LeviProductPresentation
end ClassicalFPP
