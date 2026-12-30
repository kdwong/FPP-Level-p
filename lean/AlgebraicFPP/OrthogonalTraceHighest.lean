import AlgebraicFPP.UnitaryPlaneWeights
import AlgebraicFPP.CompactTranslation
import AlgebraicFPP.TangentHighestEquiv
import AlgebraicFPP.CoveringCompactHighest

/-! Highest weight under the differential of the determinant twist on an
orthogonal Levi summand. -/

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

open CompactFactor
local notation "𝔨₁" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁)

namespace SectionSeven.LeviCover

variable (L : LeviCover Γ₀ γ₁ γ₂ Z₀ J W)
  (f : g₁ ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
  (hm : UnitaryPlaneMatrices C (fun X ↦ f (L.map.lie.symm X).1) e l r)
  {σ : CompactType A₂} {ξ : Dual ℂ D.h}
  (S : ExteriorCartan C L.map.coordinates σ ξ)

include hm in
theorem trace_highest (R : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀) (hR : ∀ D, S.lift D = R D)
    (u : ℝ) (τ : CompactType A₁) (w : UnitaryWeight p q)
    (hw : UnitaryCompactHighest (p := p) (q := q) (fun D ↦ f (P₁.inclusion D)) 0 τ w)
    (ℓ : 𝔨₁ →ₗ⁅ℂ⁆ ℂ) (hℓ : ∀ Z, ℓ Z = -(u : ℂ) * (f (P₁.inclusion Z)).trace) :
    C.TangentHighest ((shiftedAction (compactAction τ) ℓ).comp ((pr₁).comp R))
      (orthogonalUnitaryWeight e l r w + planeDeterminant e l r (-u)) := by
  letI := τ.action
  have hh := L.translated_first_highest C f hm S 0 τ w hw
  rw [neg_zero,planeDeterminant_zero,add_zero] at hh
  obtain ⟨v,hv,hd,hu⟩ := hh
  have hi (Y : 𝔨) := (L.tangent_projections Y (S.lift Y) (S.lifts Y)).1
  refine ⟨v,hv,?_,?_⟩
  · intro H
    have ht : ℓ (pr₁ (S.lift (C.tangent H))) = planeDeterminant e l r (-u) H := by
      rw [hℓ,hi,PairCover.row_trace]
      simp only [hm.top,hm.bottom,if_true,planeDeterminant,LinearMap.add_apply,
        LinearMap.sum_apply,LinearMap.smul_apply,Complex.ofReal_neg,smul_eq_mul,
        mul_add,Finset.mul_sum]
    change compactAction τ (pr₁ (R (C.tangent H))) v + ℓ (pr₁ (R (C.tangent H))) • v = _
    rw [← hR,ht,LinearMap.add_apply,add_smul]
    exact congrArg (fun z ↦ z + planeDeterminant e l r (-u) H • v) (hd H)
  intro Y hY
  obtain ⟨h₁,h₂⟩ := hm.upper Y hY
  have ht : ℓ (pr₁ (S.lift Y)) = 0 := by
    rw [hℓ,hi,PairCover.row_trace]
    simp only [show ∀ i : Fin p,
        f (L.map.lie.symm (Q.leviPair.inclusion Y)).1 ((a₁) i) ((a₁) i) = 0 from
          fun i ↦ h₁ i i (lt_irrefl _),
      show ∀ j : Fin q,
        f (L.map.lie.symm (Q.leviPair.inclusion Y)).1 ((a₂) j) ((a₂) j) = 0 from
          fun j ↦ h₂ j j (lt_irrefl _),Finset.sum_const_zero,add_zero,mul_zero]
  change compactAction τ (pr₁ (R Y)) v + ℓ (pr₁ (R Y)) • v = 0
  rw [← hR,ht,zero_smul,add_zero]
  exact hu Y hY

end SectionSeven.LeviCover
end ClassicalFPP
