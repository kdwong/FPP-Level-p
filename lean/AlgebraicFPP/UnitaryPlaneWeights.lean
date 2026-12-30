import AlgebraicFPP.UnitaryPlaneMatrices
import AlgebraicFPP.CoverTangentProjection

/-! Identification of all translated highest weights on the first
summand of a unitary Levi cover. -/

noncomputable section
open LieAlgebra Module Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionThree ClassicalFPP.SectionFour ClassicalFPP.SectionFive
open ClassicalFPP.SectionSeven TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 460000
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

namespace SectionSeven.LeviCover

variable (L : LeviCover Γ₀ γ₁ γ₂ Z₀ J W)
  (f : g₁ ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
  (hm : UnitaryPlaneMatrices C (fun X ↦ f (L.map.lie.symm X).1) e l r)
  {σ : CompactType A₂} {ξ : Dual ℂ D.h}
  (S : ExteriorCartan C L.map.coordinates σ ξ)

include hm in
theorem translated_first_highest (u : ℝ) (τ : CompactType A₁) (w : UnitaryWeight p q)
    (hw : UnitaryCompactHighest (p := p) (q := q) (fun D ↦ f (P₁.inclusion D)) u τ w) :
    S.FirstHighest τ (orthogonalUnitaryWeight e l r w + planeDeterminant e l r (-u)) := by
  obtain ⟨v,hv,hd,hu⟩ := hw
  have hi (Y : 𝔨) := (L.tangent_projections Y (S.lift Y) (S.lifts Y)).1
  refine ⟨v,hv,?_,?_⟩
  · intro H
    have h₁ (i j : Fin p) :
        f (P₁.inclusion (pr₁ (S.lift (C.tangent H)))) ((a₁) i) ((a₁) j) =
          if i = j then e (.inl (l i)) H else 0 := by
      rw [hi]
      exact hm.top H i j
    have h₂ (i j : Fin q) :
        f (P₁.inclusion (pr₁ (S.lift (C.tangent H)))) ((a₂) i) ((a₂) j) =
          if i = j then e (.inr (r i)) H else 0 := by
      rw [hi]
      exact hm.bottom H i j
    have h := hd (pr₁ (S.lift (C.tangent H)))
      (fun i j hij ↦ (h₁ i j).trans (if_neg hij))
      (fun i j hij ↦ (h₂ i j).trans (if_neg hij))
    rw [planeDeterminant_subtract]
    simp only [h₁,h₂,if_true] at h
    exact h
  intro Y hY
  obtain ⟨ht,hb⟩ := hm.upper Y hY
  apply hu (pr₁ (S.lift Y))
  · intro i j hij
    dsimp only
    rw [hi]
    exact ht i j hij
  intro i j hij
  dsimp only
  rw [hi]
  exact hb i j hij

include hm in
theorem translated_unitary_weights {F : UnitarySignatureContext P₁ p q} (u : ℝ)
    (hw : ∀ w hw, UnitaryCompactHighest (p := p) (q := q)
      (fun D ↦ f (P₁.inclusion D)) u (F.compactType w hw) w) :
    S.UnitaryWeights F e l r (planeDeterminant e l r (-u)) :=
  fun w h ↦ L.translated_first_highest C f hm S u _ w (hw w h)

end SectionSeven.LeviCover
end ClassicalFPP
