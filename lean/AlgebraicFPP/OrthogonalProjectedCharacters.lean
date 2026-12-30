import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryCompactDifferential
import AlgebraicFPP.OrthogonalTraceHighest
import AlgebraicFPP.ExteriorFirstHighest
import AlgebraicFPP.CompactHighestLift
import AlgebraicFPP.CoveringCompactRestriction
import AlgebraicFPP.UnitaryShiftTrace
import AlgebraicFPP.UnitaryProjection

/-! The determinant translation is an algebraic character of the
actual compact group of the first summand. -/

noncomputable section
open LieAlgebra Module Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionThree ClassicalFPP.SectionFour ClassicalFPP.SectionFive
open ClassicalFPP.SectionSeven TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

attribute [local instance 100] LieRing.ofAssociativeRing
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)

variable {Γ₀ : PairConjugation Q.leviPair} {Z₀ : Representations.{0} Q.leviPair}
  {a b p q : ℕ} {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {l : Fin p ↪o Fin a} {r : Fin q ↪o Fin b}

local notation "a₁" => (fun i : Fin p ↦ (finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q)))
local notation "a₂" => (fun j : Fin q ↦ (finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q)))

open CompactFactor
local notation "𝔨₁" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁)

namespace SectionSeven.LeviCover

variable (L : LeviCover Γ₀ γ₁ γ₂ Z₀ J W)
  (f : g₁ ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
  (hm : UnitaryPlaneMatrices C (fun X ↦ f (L.map.lie.symm X).1) e l r)
  (k₁ : CompactRealization γ₁) (k₂ : CompactRealization γ₂)
  (hc₁ : ∀ x : ℂ ⊗[ℝ] A₁, x*x = x → x = 0 ∨ x = 1)
  (hc₂ : ∀ x : ℂ ⊗[ℝ] A₂, x*x = x → x = 0 ∨ x = 1)
  (i₁ : Function.Injective P₁.inclusion) (i₂ : Function.Injective P₂.inclusion)
variable {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁))]

open scoped ComplexConjugate

private theorem projected_weights
    {φ : B →ₐc[ℂ] (Bprod)} (hi : Function.Injective φ)
    (θ : LeviCompactType B) (ξ ν : Dual ℂ D.h) (hθ : C.IsLeviHighestWeight θ ξ)
    (R : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀) (π : 𝔨 →ₗ⁅ℂ⁆ 𝔨₁) (heq : π = (pr₁).comp R)
    (hr : ∀ D, coordinateTangentMap (A := B) (B := Bprod) φ (R D) = D)
    (hp : FirstProjection (A₁ := A₁) (A₂ := A₂) C R ξ ν)
    (τ : CompactType A₁) (σ : CompactType A₂)
    (hprod : IsRationalProductCompactType τ σ (liftedType φ.toCoalgHom hi θ)) :
    ∃ E : ExteriorCartan C φ σ (ξ - ν), (∀ Z, E.lift Z = R Z) ∧
      C.TangentHighest ((compactAction τ).comp π) ν := by
  subst π
  obtain ⟨E,hE⟩ := ExteriorCartan.from_projection (A₁ := A₁) (A₂ := A₂) (φ := φ)
    C R hr hp hi θ hθ (τ := τ) (σ := σ) hprod
  exact ⟨E,hE,ExteriorCartan.first_tangent (A₁ := A₁) (A₂ := A₂) (η := ξ) (ν := ν)
    (φ := φ) C R hi θ hθ (τ := τ) (σ := σ) hprod E hE⟩

set_option Elab.async false in
set_option maxHeartbeats 650000 in
include hc₁ in
private theorem character_from_factors
    {φ : B →ₐc[ℂ] (Bprod)} (hi : Function.Injective φ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (b : RationalRepresentation A₁ V)
    (θ : LeviCompactType B)
    (ξ ν : Dual ℂ D.h) (τ : CompactType A₁) (σ : CompactType A₂)
    (hprod : IsRationalProductCompactType τ σ (liftedType φ.toCoalgHom hi θ))
    (hτ : τ.Occurs b) (hθ : C.IsLeviHighestWeight θ ξ)
    (R : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀) (hr : ∀ D, coordinateTangentMap (A := B) (B := Bprod) φ (R D) = D)
    (π : 𝔨 →ₗ⁅ℂ⁆ 𝔨₁) (heq : π = (pr₁).comp R) (hs : Function.Surjective π)
    (hp : FirstProjection (A₁ := A₁) (A₂ := A₂) C R ξ ν)
    (δ : CompactType A₁) (ℓ : g₁ →ₗ⁅ℂ⁆ ℂ)
    (hℓ : ∀ X, ℓ (γ₁.lie X) = -conj (ℓ X))
    (hh : ∀ (E : ExteriorCartan C φ σ (ξ - ν)),
      (∀ Z, E.lift Z = R Z) →
      C.TangentHighest ((shiftedAction (compactAction δ) (ℓ.comp P₁.inclusion)).comp
        π) ν) :
    ∃ χ : PairCharacter P₁, χ.differential = ℓ ∧ χ.IsUnitary γ₁ ∧
      (δ.translated χ.value).Occurs b := by
  have hpair := projected_weights (A₁ := A₁) (A₂ := A₂) (φ := φ)
    C hi θ ξ ν hθ R π heq hr hp τ σ hprod
  exact translated_of_lift (A := A₁) (g := g₁) (P := P₁) (B₀ := B)
    (P₀ := P₀) (D := D) (Q := Q) hc₁ C γ₁ ℓ hℓ δ τ π hs ν (p := fun E : ExteriorCartan C φ σ (ξ - ν) ↦ ∀ Z, E.lift Z = R Z) hh hpair (V := V) b hτ


include hc₁ in
/-- A compact type of the Levi on the finite cover determines the
character translate of its first factor from its projected weight. -/
theorem character_on_first_projection
    {φ : B →ₐc[ℂ] (Bprod)} (hi : Function.Injective φ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (b : RationalRepresentation A₁ V)
    (θ : LeviCompactType B) (ξ ν : Dual ℂ D.h) (hθ : C.IsLeviHighestWeight θ ξ)
    (s : CompactType A₂ → Prop)
    (ht : ∃ τ σ, IsRationalProductCompactType τ σ (liftedType φ.toCoalgHom hi θ) ∧
      τ.Occurs b ∧ s σ)
    (R : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀) (hr : ∀ D, coordinateTangentMap (A := B) (B := Bprod) φ (R D) = D)
    (π : 𝔨 →ₗ⁅ℂ⁆ 𝔨₁) (heq : π = (pr₁).comp R) (hs : Function.Surjective π)
    (hp : FirstProjection (A₁ := A₁) (A₂ := A₂) C R ξ ν)
    (δ : CompactType A₁) (ℓ : g₁ →ₗ⁅ℂ⁆ ℂ)
    (hℓ : ∀ X, ℓ (γ₁.lie X) = -conj (ℓ X))
    (hh : ∀ (σ : CompactType A₂) (E : ExteriorCartan C φ σ (ξ - ν)),
      (∀ Z, E.lift Z = R Z) →
      C.TangentHighest ((shiftedAction (compactAction δ) (ℓ.comp P₁.inclusion)).comp
        π) ν) :
    ∃ χ : PairCharacter P₁, χ.differential = ℓ ∧ χ.IsUnitary γ₁ ∧
      (δ.translated χ.value).Occurs b := by
  obtain ⟨τ,σ,hprod,hτ,_⟩ := ht
  exact character_from_factors (A₁ := A₁) (A₂ := A₂) (P₁ := P₁) (γ₁ := γ₁)
    (φ := φ) (V := V) C hc₁ hi b θ ξ ν τ σ hprod hτ hθ R hr π heq hs hp δ ℓ hℓ (hh σ)

end SectionSeven.LeviCover
end ClassicalFPP
