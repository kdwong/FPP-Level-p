import AlgebraicFPP.CoverCartanHighest
import ClassicalFPP.SectionSevenCoveredFactor

/-! The compact transfer for the constituent selected by Theorem 2.3. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ A₁ A₂ B g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [ρP : P.pairCoordinates.Presentation] [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  {P₁ : CartanPair A₁ g₁} [P₁.pairCoordinates.Presentation] (D₁ : CompactWeightData P₁)
  {g₂ : Type} [LieRing g₂] [LieAlgebra ℂ g₂]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation] {γ₂ : PairConjugation P₂}
  {γ₁ : PairConjugation P₁.pairCoordinates}
  {J : Representations.{0} P₁.pairCoordinates} {W : Representations.{0} P₂}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀} {ω : Dual ℂ D.h}
  (h23 : ABPTV.Theorem23Statement P) (I : ABPTV.BottomLayerInput C X)

local notation "Z" => I.selectedLevi h23
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B

theorem coveredFactor_of_first_weight
    (hμ : I.lowestType = μ) (hω : I.weight = ω)
    (M : LeviCover (Q.leviPairConjugation C.realAdjoint) γ₁ γ₂ (Z).inducing J W)
    (k : SectionFive.CompactRealization γ₁) (m : SectionFive.CompactRealization γ₂)
    (irr : W.IsIrreducible)
    (r : D.h →ₗ[ℂ] D₁.h) (ν : Dual ℂ D₁.h)
    (h₁ : ∀ e : ℂ ⊗[ℝ] A₁, e * e = e → e = 0 ∨ e = 1)
    (h₂ : ∀ e : ℂ ⊗[ℝ] A₂, e * e = e → e = 0 ∨ e = 1)
    (i₂ : Function.Injective P₂.inclusion)
    (hc : ∀ H, (M.map.lie.symm (Q.leviPair.inclusion (C.tangent H))).1 = (r H).val.val)
    (hp : ∀ Y : 𝔨, Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
      ∃ y : positiveRootSubalgebra D₁.h D₁.positiveElement,
        (M.map.lie.symm (Q.leviPair.inclusion Y)).1 = y.val.val)
    {ι : Type} (b : Basis ι ℂ D₁.h)
    (hw : ∀ i, ∃ H, r H = b i ∧
      (M.map.lie.symm (Q.leviPair.inclusion (C.tangent H))).2 = 0 ∧ (Z).lowestWeight H = ν (b i)) :
    (∃ τ : CompactType A₁, τ.Occurs J.coaction ∧ D₁.IsHighestWeight τ ν) ∧
      CoveredFactor D X μ ω h23 D₁ r ν γ₁ J := by
  obtain ⟨hτ,σ,hσ,⟨S⟩⟩ := M.first_cartan_highest C D₁ k m
    (Z).lowestType (Z).lowest.1 (Z).lowestWeight (Z).lowest.2.1 r ν h₁ h₂ i₂ hc hp b hw
  exact ⟨hτ,.mk I hμ hω M m irr σ hσ S⟩

end ClassicalFPP.SectionSeven
