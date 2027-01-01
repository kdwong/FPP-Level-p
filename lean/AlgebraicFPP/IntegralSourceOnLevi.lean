import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralPositionTheorem
import AlgebraicFPP.IntegralProjectedFactor
import AlgebraicFPP.IntegralTailSource
import AlgebraicFPP.IntegralCartan

/-! The retained compact positions and the two restricted parameters
are realized on the very same irreducible module. -/
set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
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

local notation "c₀" => s.fullBasis
  (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)

theorem integral_source_on_levi
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (R : SpinTorus D (Basis.ofEquivFun (coords)))
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hN : D.HasKillingNorm)
    (hreal : C.fineParameter I h23 - Q.rhoU ∈ Q.C.rootSystem.rootSpan ℝ)
    (hμ : I.lowestType = μ) (hw : I.weight = integralRows (ec) α β)
    (hx : ∀ i, (ec) (.inl i) C.compactGrading = 0 ↔ a - r ≤ i.val)
    (hy : ∀ i, (ec) (.inr i) C.compactGrading = 0 ↔ b - t ≤ i.val)
    (ha : I.lambdaA = integralContentWeight (ec) α β ε δ) :
    IntegralTailSource P hθ D hD hr ht s h23 α β X μ
      (fun i ↦ ((c₀).repr (C.fineParameter I h23) i).re) := by
  obtain ⟨A,_,_,_,K₁,hK₁,P₁,R₁,hP₁,hθ₁,D₁,hD₁,Y,τ,p,hp₁,hN₁,hpos₁,hT,hc₁,
    hY,hmin,hτ,tail,pos,H,hχ⟩ :=
    retained_integral_positions P hθ D Q C hD hr ht s h23 I K hp R hpos hε hδ hN hreal hμ hw hx hy
  obtain ⟨V,hm,hpair⟩ := IsOrthogonalFactor.integral_projection P hθ D Q C hD hr ht s h23 I
    (IntegralCut.values α β ε δ) ha hreal H
  exact ⟨A,inferInstance,inferInstance,inferInstance,K₁,hK₁,P₁,R₁,hP₁,hθ₁,D₁,hD₁,Y,τ,p,
    s.tail hr ht,hp₁,hN₁,hpos₁,hT,hc₁,hY,hmin,hτ,tail,pos,hχ,V,hm,hpair⟩

#print axioms integral_source_on_levi
end ClassicalFPP.SectionSix
