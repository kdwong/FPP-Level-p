import ClassicalFPP.SectionEightComponentMinimum
import ClassicalFPP.SectionEightComponentDualInjective
import AlgebraicFPP.TranslatedUnitaryTypes
import ClassicalFPP.SectionFourActualUnitaryWitness

/-! The prescribed lowest compact weight descends to the ordinary unitary component. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
  (k₁ : SectionFive.CompactRealization γ₁) (k₂ : SectionFive.CompactRealization γ₂)
  (hc₁ : ∀ x : ℂ ⊗[ℝ] A₁, x*x = x → x = 0 ∨ x = 1)
  (hc₂ : ∀ x : ℂ ⊗[ℝ] A₂, x*x = x → x = 0 ∨ x = 1)
  (hi₁ : Function.Injective M.inclusion) (hi₂ : Function.Injective N.inclusion)
  {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]
  [Nontrivial (Fin n)]

include hg k₁ k₂ hc₁ hc₂ hi₁ hi₂ in
/-- Restricting a lowest compact type to a positive component and
translating both rows gives a lowest compact type of the ordinary
unitary summand, with all ties included. -/
theorem component_lowest
    (e : g₁ ≃ₗ⁅ℂ⁆ (L₀)) (f : g₂ ≃ₗ⁅ℂ⁆ (L₂))
    {T : UnitarySignatureContext P' p₀ q₀} (E : UnitaryMatrixCoordinates T)
    (hc : E.HasStandardCompactTypes)
    (π : PairCover T.conjugation γ₁) (χ : PairCharacter M) (u : ℝ)
    (hπ : ∀ x, E.lie (π.lie x) = C.unitaryLie V S hg a ha (e x))
    (ht : ∀ x, χ.differential x = -(u : ℂ) * (C.unitaryLie V S hg a ha (e x)).trace)
    (X : Representations.{0} P') (L : LeviCover Γ γ₁ γ₂ Z (π.shifted χ X) W)
    (hl : ∀ x y, (L.map.lie (x,y)).val = (e x).val + (f y).val)
    (hZ : Z.IsIrreducible) (θ : LeviCompactType F) (ξ : Module.Dual ℂ D.h)
    (hθ : V.IsLeviLowest Z θ ξ)
    (he : ξ + 2 • V.leviRhoCompact = C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact))
    (v : UnitaryWeight p₀ q₀) (hv : v = C.componentWeight S a ξ u) :
    T.IsLowestOnModule X v := by
  let r := e.trans (C.unitaryLie V S hg a ha)
  obtain ⟨τ,σ,hprod,ho,hσ,U,hU⟩ := C.component_exterior V S hg a ha L k₁ k₂
    hc₁ hc₂ hi₁ hi₂ e f hl θ ξ hθ.1 hθ.2.1 he u v hv
  obtain ⟨b,hb,hbo,hbh⟩ := E.translated_label π χ r hπ u ht hc X τ ho
  have h₁ := U.tensor_highest (hU τ b hbh) L.map.injective θ hprod
  have hx := V.leviHighestWeight_unique θ h₁ hθ.2.1
  have hbv : b = v := by
    apply C.componentDual_injective S a ha
    apply sub_eq_zero.mp
    calc
      _ = (C.componentDual S a b + C.componentTwist S a u +
          (ξ - (C.componentDual S a v + C.componentTwist S a u))) - ξ := by abel
      _ = 0 := sub_eq_zero.mpr hx
  subst b
  refine ⟨hb,hbo,?_⟩
  intro w hw ho'
  exact C.cost_of_component_type V S hg a ha L k₁ k₂ hZ θ ξ hθ he u v w hv
    σ hσ U _ ((π.shifted_occurs χ X _).mpr ho')
    (hU _ w (E.translated_highest π χ r hπ u ht hc w hw))

end StarCoordinates

end ClassicalFPP.SectionEight
