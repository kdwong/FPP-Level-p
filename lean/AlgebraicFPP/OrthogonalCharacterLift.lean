import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalProjectedCharacters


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


private abbrev liftedCharacter
    {φ : B →ₐc[ℂ] (Bprod)} (hi : Function.Injective φ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (b : RationalRepresentation A₁ V)
    (θ : LeviCompactType B) (ξ ν : Dual ℂ D.h) (hθ : C.IsLeviHighestWeight θ ξ)
    (s : CompactType A₂ → Prop)
    (R : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀) (hr : ∀ D, coordinateTangentMap (A := B) (B := Bprod) φ (R D) = D)
    (ht : ∃ τ σ, IsRationalProductCompactType τ σ (liftedType φ.toCoalgHom hi θ) ∧
      τ.Occurs b ∧ s σ) :=
  character_on_first_projection (A₁ := A₁) (A₂ := A₂) (P₁ := P₁) (γ₁ := γ₁)
    (φ := φ) (V := V) C hc₁ hi b θ ξ ν hθ s ht R hr _ rfl

private abbrev character_of_projected_type (θ : LeviCompactType B)
    (ξ ν : Dual ℂ D.h) (ho : θ.Occurs Z₀.coaction) (hθ : C.IsLeviHighestWeight θ ξ)
    (R : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀)
    (hr : ∀ D, coordinateTangentMap (A := B) (B := Bprod) L.map.coordinates (R D) = D) :=
  liftedCharacter (A₁ := A₁) (A₂ := A₂) (P₁ := P₁) (γ₁ := γ₁)
    (φ := L.map.coordinates) (V := J.V) C hc₁ L.map.injective J.coaction θ ξ ν hθ
    (fun σ ↦ σ.Occurs W.coaction) R hr
    (compact_factors (P := Q.leviPair) (P₁ := P₁) (P₂ := P₂)
      (Z := Z₀) (J := J) (W := W) L k₁ k₂ θ ho)

include hm k₁ k₂ in
theorem plane_character (θ : LeviCompactType B) (ξ : Dual ℂ D.h)
    (ho : θ.Occurs Z₀.coaction) (hθ : C.IsLeviHighestWeight θ ξ)
    (u : ℝ) (w : UnitaryWeight p q) (hw : w.IsDominantIntegral)
    (hp : FirstProjection (A₁ := A₁) (A₂ := A₂) C (L.compactLift C hc₁ hc₂ i₁ i₂) ξ
      (orthogonalUnitaryWeight e l r w + planeDeterminant e l r (-u)))
    {F : UnitarySignatureContext P' p q} (N : UnitaryMatrixCoordinates F)
    (hb : N.HasStandardCompactTypes) (π : PairCover F.conjugation γ₁)
    (hπ : ∀ z, N.lie (π.lie z) = f z) :
    ∃ χ : PairCharacter P₁, χ.differential = N.shiftTrace π u ∧ χ.IsUnitary γ₁ ∧
      (π.shiftedType χ (F.compactType w hw)).Occurs J.coaction := by
  let δ := corestrictCompactType π.coordinates.toCoalgHom π.injective (F.compactType w hw)
  have hδ : UnitaryCompactHighest (p := p) (q := q) (fun D ↦ f (P₁.inclusion D)) 0 δ w := by
    have h := π.restrictedType_highest N.lie _ w (N.compact_highest hb w hw)
    simp only [hπ] at h
    exact h
  refine L.character_of_projected_type C k₁ k₂ hc₁ θ ξ (orthogonalUnitaryWeight e l r w + planeDeterminant e l r (-u)) ho hθ
    (L.compactLift C hc₁ hc₂ i₁ i₂) (L.compactLift_right C hc₁ hc₂ i₁ i₂)
    (L.compactFirst_surjective C hc₁ hc₂ i₁ i₂) hp δ
    (N.shiftTrace π u) (N.shiftTrace_skew π u) ?_
  intro σ E hE
  exact L.trace_highest C f hm E (L.compactLift C hc₁ hc₂ i₁ i₂) hE u δ w hδ
    ((N.shiftTrace π u).comp P₁.inclusion) (by
      intro D
      change N.shiftTrace π u (P₁.inclusion D) = _
      rw [N.shiftTrace_apply,hπ])

end SectionSeven.LeviCover
end ClassicalFPP

