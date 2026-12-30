import AlgebraicFPP.CoverSelectedHighest
import AlgebraicFPP.CoverFirstPositive
import AlgebraicFPP.SignatureTailCoordinates
import AlgebraicFPP.SignatureTailPositive
import AlgebraicFPP.SignatureTailFactors

/-! Highest weight of the retained factor of the orthogonal Levi subgroup. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor TauCeti.Comodule Langlands.LinearAlgebraicGroups
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
  {A₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  (P₁ : CartanPair A₁ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)))
open SectionFour SectionSeven
local notation "ψ" => signaturePairedComplexificationEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht
open SectionEight
variable [ρP : P.pairCoordinates.Presentation] [P₁.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
  (hθ₁ : P₁.theta = signatureRealCartan (Fin ε) (Fin r) (Fin δ) (Fin t))
  (D₁ : CompactWeightData P₁)
  (hD₁ : D₁.h = signatureStandardCompactCartan (Fin ε) (Fin r) (Fin δ) (Fin t) P₁)

local notation "q₀" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "q₁" => signatureChosenCompactCartanEquiv (Fin ε) (Fin r) (Fin δ) (Fin t) P₁ D₁ hθ₁ hD₁
local notation "b₀" => Basis.ofEquivFun (q₀)
local notation "b₁" => Basis.ofEquivFun (q₁)
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
  [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
local notation "l₀" => SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "X₀" => Q.grading.val
local notation "S₀" => Set.range (j₀)
local notation "U" => block (φ) (S₀) (X₀)
local notation "L₂" => block (φ) (S₀)ᶜ (X₀)

variable {A₂ : Type} [CommRing A₂] [HopfAlgebra ℝ A₂]
  {γ₁ : PairConjugation P₁.pairCoordinates} {J : Representations.{0} P₁.pairCoordinates}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀} {ω : Dual ℂ D.h}
  (h23 : ABPTV.Theorem23Statement P) (I : ABPTV.BottomLayerInput C X)

local notation "Z" => I.selectedLevi h23

theorem signature_tail_highest
    (hμ : I.lowestType = μ) (hω : I.weight = ω)
    {N : GKCoordinates (ℂ ⊗[ℝ] A₂) (L₂)} [N.Presentation]
    {γ₂ : PairConjugation N} {W : Representations.{0} N}
    (M : LeviCover (Q.leviPairConjugation C.realAdjoint) γ₁ γ₂ (Z).inducing J W)
    (k : SectionFive.CompactRealization γ₁) (m : SectionFive.CompactRealization γ₂)
    (irr : W.IsIrreducible)
    (e : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (U))
    (hL : ∀ x y, (M.map.lie (x,y)).val = (e x).val + y.val)
    (hM : ∀ x, ((φ) (e x).val).val.submatrix (j₀) (j₀) = ((ψ) x).val)
    (p : D.h →ₗ[ℂ] D₁.h)
    (hp : ∀ H : D.h, ((φ) H.val.val).val.submatrix (j₀) (j₀) = ((ψ) (p H).val.val).val)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hpos₁ : D₁.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P₁ D₁ hθ₁ hD₁)
    (hN₁ : D₁.HasKillingNorm)
    (h₁ : ∀ u : ℂ ⊗[ℝ] A₁, u * u = u → u = 0 ∨ u = 1)
    (h₂ : ∀ u : ℂ ⊗[ℝ] A₂, u * u = u → u = 0 ∨ u = 1)
    (i₂ : Function.Injective N.inclusion)
    (ν : Dual ℂ D₁.h)
    (hwt : ∀ i, (Z).lowestWeight ((b₀) (tailSlots hr ht i)) = ν ((b₁) i)) :
    (∃ τ : CompactType A₁, τ.Occurs J.coaction ∧ D₁.IsHighestWeight τ ν) ∧
      CoveredFactor D X μ ω h23 D₁ p ν γ₁ J := by
  have hc := signature_tail_first P hr ht P₁ D D₁ C e M.map.lie hL hM p hp
  have he := signature_tail_positive P hr ht P₁ hθ D hD hθ₁ D₁ hD₁ p hp hpos hpos₁
  have hrp := M.first_positive C D₁ p hN₁ he h₁ h₂ i₂ hc
  refine coveredFactor_of_first_weight C D₁ h23 I hμ hω M k m irr p ν h₁ h₂ i₂ hc hrp (b₁) ?_
  intro i
  exact ⟨(b₀) (tailSlots hr ht i),
    signature_tail_coordinates P hr ht P₁ hθ D hD hθ₁ D₁ hD₁ p hp i,
    signature_tail_second P hr ht hθ D hD C e M.map.lie hL i, hwt i⟩

end ClassicalFPP.SectionSix
