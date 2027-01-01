import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralRetainedSummand
import AlgebraicFPP.IntegralTailGram
import AlgebraicFPP.SignatureTailImages
import AlgebraicFPP.PlaneResidualData
import AlgebraicFPP.SignatureTailSummand
import AlgebraicFPP.Symplectic.SelectedParameter

/-! Positions and lowest type of the retained integral constituent in Proposition 6.4. -/

set_option Elab.async false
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
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD

local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "d₀" => (dC) (fun i ↦ (basis₀) i C.compactGrading)
local notation "X₀" => Q.grading.val

local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD

open SectionSeven
variable {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
local notation "l₀" => SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht
local notation "S₀" => Set.range (j₀)
local notation "ψ" => signaturePairedComplexificationEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "θ₁" => signatureRealCartan (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "U" => block (φ) (S₀) (X₀)
local notation "U₁" => summandTangents Q (φ) (S₀)
local notation "A₁" => coordinate (U₁)
local notation "U₂" => summandTangents Q (φ) (S₀)ᶜ
local notation "A₂" => coordinate (U₂)
local notation "L₂" => block (φ) (S₀)ᶜ (X₀)
open CategoryTheory Langlands.LinearAlgebraicGroups SectionFour
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [Nonempty (OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t))]
local notation "π₁" => CompactFactor.restrict (U₁)
variable {α : Weight a} {β : Weight b} (s : PlaneSigns a b ε δ)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (h23 : ABPTV.Theorem23Statement P) (I : ABPTV.BottomLayerInput C X)
local notation "ec" => s.basis (basis₀)
local notation "Z" => I.selectedLevi h23
local notation "Yt" => signatureChosenCompactDualBasis (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "Tt" => signatureChosenCompactCartanEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "Ct" => signatureStandardCompactCartan (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "Ht" => signatureChosenPositiveElement (Fin ε) (Fin δ)

/-- The Levi factor selected by Theorem 2.3 has the retained compact type
as a lowest type, and its compact types lift through the product cover. -/
theorem retained_integral_positions
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (R : SpinTorus D (Basis.ofEquivFun (coords)))
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hN : D.HasKillingNorm)
    (hreal : C.fineParameter I h23 - Q.rhoU ∈ Q.C.rootSystem.rootSpan ℝ)
    (hμ : I.lowestType = μ) (hw : I.weight = integralRows (ec) α β)
    (hx : ∀ i, (ec) (.inl i) C.compactGrading = 0 ↔ a - r ≤ i.val)
    (hy : ∀ i, (ec) (.inr i) C.compactGrading = 0 ↔ b - t ≤ i.val) :
    ∃ (A : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A) (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A))
      (K₁ : ABPTV.CompactRealization A) (_ : PreconnectedSpace K₁.K)
      (P₁ : CartanPair A (l₀)) (R₁ : P₁.pairCoordinates.Presentation)
      (hP₁ : P₁.AdjointDefinedOverReal) (hθ₁ : P₁.theta = (θ₁))
      (D₁ : CompactWeightData P₁) (hD₁ : D₁.h = (Ct) P₁)
      (Y : HC.{0} R₁.pair) (τ : CompactType A) (p : D.h →ₗ[ℂ] D₁.h),
      let f := (s.tail hr ht).basis ((Yt) P₁ D₁ hθ₁ hD₁)
      HasSignatureAction P₁ ∧ D₁.HasKillingNorm ∧
      D₁.positiveElement = (Ht) P₁ D₁ hθ₁ hD₁ ∧
      Nonempty (SpinTorus D₁ (Basis.ofEquivFun ((Tt) P₁ D₁ hθ₁ hD₁))) ∧
      (∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1) ∧
      Simple Y ∧ D₁.IsLowest (ABPTV.inCoordinates R₁ Y).coaction τ ∧
      D₁.IsHighestWeight τ (integralRows f (tailWeight α hr) (tailWeight β ht)) ∧ TailProjection (ec) f p hr ht ∧
      RetainedPositions D X μ (integralRows (ec) α β) h23 D₁ p (integralRows f (tailWeight α hr) (tailWeight β ht))
        hP₁ (ABPTV.inCoordinates R₁ Y) ∧
      IsOrthogonalFactor P Q hr ht (Z).inducing
        (P₁.pairCoordinatesConjugation hP₁) (ABPTV.inCoordinates R₁ Y) ∧
      ∃ T : PositiveCartan (ℂ ⊗[ℝ] l₀), T.HasRealInfinitesimalCharacter (ABPTV.inCoordinates R₁ Y).action := by
  obtain ⟨P₁,R₁,hP₁,hθ₁,D₁,hD₁,Y,τ,p,hp₁,hN₁,hpos₁,⟨T₁⟩,hY,ho,hτ,tail,fac,chosen,_,hχ⟩ :=
    retained_integral_factor P hθ D Q C hD hr ht s h23 I K hp R hpos hμ hw hx hy
  let hf := CompactFactor.finite_type (U₁)
  obtain ⟨K₁,hK₁⟩ := compact_component (U₁) K
  have h₁ := generated_connected (U₁)
  have hmin := CoveredFactor.lowest_of_integral_tail (D := D) (D₁ := D₁)
    (α := α) (β := β) (hr := hr) (ht := ht) (E := Basis.ofEquivFun (coords))
    (F := Basis.ofEquivFun ((Tt) P₁ D₁ hθ₁ hD₁)) (s := s) fac K₁ R T₁
    (signature_original_shifted_weight_coordinates P D hθ hD hpos hε hδ)
    (signature_original_shifted_weight_coordinates P₁ D₁ hθ₁ hD₁ hpos₁ hε hδ)
    (compact_gram_of_killing P hθ D hD C hε hδ hN)
    (integral_tail_gram P₁ hθ₁ D₁ hD₁ hN₁ hP₁ h₁ hε hδ) tail ho hτ
  have he := retained_positions_of_cover K₁ h₁ hN₁ fac ho hτ
  exact ⟨coordinate (U₁),inferInstance,inferInstance,hf,K₁,hK₁,P₁,R₁,hP₁,hθ₁,D₁,hD₁,Y,τ,p,
    hp₁,hN₁,hpos₁,⟨T₁⟩,h₁,hY,hmin,hτ,tail,he,chosen,hχ.real P Q hr ht hreal⟩

#print axioms retained_integral_positions
end ClassicalFPP.SectionSix
