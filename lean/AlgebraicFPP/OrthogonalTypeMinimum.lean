import AlgebraicFPP.OrthogonalTypeConstraints
import AlgebraicFPP.OrthogonalCharacterLift
import AlgebraicFPP.CoveredTensorIso
import AlgebraicFPP.TranslatedUnitaryTypes
import ClassicalFPP.SectionSevenProductDescent
import ClassicalFPP.SectionFourActualUnitaryWitness

/-! Minimum norm on the ordinary unitary constituent, allowing tied minima. -/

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

open CategoryTheory CompactFactor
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

local notation "ω" => orthogonalUnitaryWeight e l r

variable (h₁ : ∀ i, (e (.inl (l i)) C.compactGrading).re = 1)
  (h₂ : ∀ j, (e (.inr (r j)) C.compactGrading).re = 1)

include hm h₁ h₂ k₁ k₂ in
theorem plane_minimum (hi : Z₀.IsIrreducible)
    (lam : Dual ℂ Q.C.h) (hc : Q.HasLeviInfinitesimalCharacter Z₀ lam)
    (θ : LeviCompactType B) (ξ μ : Dual ℂ D.h)
    (hθ : C.IsLeviLowest Z₀ θ ξ) (hμ : μ = ξ + C.noncompactShift)
    (u : ℝ) (v : UnitaryWeight p q) (hv : v.IsDominantIntegral)
    (hp : FirstProjection (A₁ := A₁) (A₂ := A₂) C (L.compactLift C hc₁ hc₂ i₁ i₂) ξ
      (ω v + planeDeterminant e l r (-u)))
    (hn : ∀ w : UnitaryWeight p q, w.rowTotal = v.rowTotal →
      D.cost μ ≤ D.cost (μ + (ω w - ω v)) → v.cost ≤ w.cost)
    {F : UnitarySignatureContext P' p q} (N : UnitaryMatrixCoordinates F)
    (hb : N.HasStandardCompactTypes) (π : PairCover F.conjugation γ₁)
    (hπ : ∀ z, N.lie (π.lie z) = f z)
    (χ : PairCharacter P₁) (hχ : χ.differential = N.shiftTrace π u)
    (X : Representations.{0} P') (ho : (F.compactType v hv).Occurs X.coaction)
    (a : π.shifted χ X ≅ J) : F.IsLowestOnModule X v := by
  obtain ⟨σ,hσ,S,_⟩ := L.exterior C hc₁ hc₂ i₁ i₂ k₁ k₂ θ hθ.1 hθ.2.1 hp
  refine ⟨hv,ho,?_⟩
  intro w hw hw'
  have ht (z : g₁) : χ.differential z = -(u : ℂ) * (f z).trace := by
    rw [hχ,N.shiftTrace_apply,hπ]
  have hτ := L.translated_first_highest C f hm S u _ w
    (N.translated_highest π χ f hπ u ht hb w hw)
  obtain ⟨T,hT,hprod⟩ := (L.replaceFirst a).product_type k₁ k₂
    ((π.shifted_occurs χ X _).mpr hw') hσ
  have he := S.tensor_highest hτ L.map.injective T hprod
  rw [show ω w + planeDeterminant e l r (-u) +
      (ξ - (ω v + planeDeterminant e l r (-u))) = ξ + (ω w - ω v) by abel] at he
  obtain ⟨h,h'⟩ := C.plane_constraints h₁ h₂ hi lam hc hθ hμ v w hT he
  exact hn w h h'

end SectionSeven.LeviCover
end ClassicalFPP
