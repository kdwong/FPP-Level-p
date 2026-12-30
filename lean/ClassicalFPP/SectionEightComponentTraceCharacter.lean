import ClassicalFPP.SectionEightComponentTraceHighest
import AlgebraicFPP.UnitaryCharacterFromLift
import AlgebraicFPP.LeviExterior

/-! The character of the first compact factor from its tangent highest weight. -/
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
variable {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁))]

include hc₁ in
/-- Comparison on the first compact tangent algebra integrates the
trace translation on the covering group. -/
theorem component_trace_character
    (R : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀) (hR : Function.Surjective ((pr₁).comp R))
    (x : 𝔨₁ →ₗ⁅ℂ⁆ (L₀)) (y : 𝔨₂ →ₗ⁅ℂ⁆ (L₂))
    (hd : ∀ z, (x (pr₁ (R z))).val + (y (pr₂ (R z))).val = Q.ambientPair.inclusion z)
    {φ : F →ₐc[ℂ] (Bprod)} {τ₂ : CompactType A₂} {ζ : Module.Dual ℂ D.h}
    (E : ExteriorCartan V φ τ₂ ζ) (hE : ∀ z, E.lift z = R z)
    (u : ℝ) (w : UnitaryWeight p₀ q₀)
    (τ₁ : CompactType A₁) (h₁ : τ₁.Occurs Y.coaction)
    (hτ : V.TangentHighest ((compactAction τ₁).comp ((pr₁).comp R))
      (C.componentDual S a w + C.componentTwist S a u))
    (hdw : w.IsDominantIntegral)
    {T : UnitarySignatureContext P' p₀ q₀} (B : UnitaryMatrixCoordinates T)
    (hb : B.HasStandardCompactTypes) (π : PairCover T.conjugation γ₁)
    (hπ : ∀ z, B.lie (π.lie (M.inclusion z)) = C.unitaryLie V S hg a ha (x z)) :
    ∃ χ : PairCharacter M, χ.differential = B.shiftTrace π u ∧ χ.IsUnitary γ₁ ∧
      (π.shiftedType χ (T.compactType w hdw)).Occurs Y.coaction := by
  let R₁ : 𝔨 →ₗ⁅ℂ⁆ 𝔨₁ := (pr₁).comp R
  let f : 𝔨₁ → UnitaryMatrixLie p₀ q₀ := fun z ↦ C.unitaryLie V S hg a ha (x z)
  let ξ : V.Weight := C.componentDual S a w + C.componentTwist S a u
  change Function.Surjective R₁ at hR
  change V.TangentHighest ((compactAction τ₁).comp R₁) ξ at hτ
  change ∀ z, B.lie (π.lie (M.inclusion z)) = f z at hπ
  refine B.character_of_translated_type (Q := M) (B₀ := F) (Q₀ := Q)
    π V hc₁ hb R₁ hR f hπ u w hdw ξ ?_ τ₁ hτ Y h₁
  intro δ hδ ℓ hℓ
  exact C.component_translated_highest V S hg a ha R x y hd E hE u δ w hδ ℓ hℓ

end StarCoordinates

end ClassicalFPP.SectionEight
