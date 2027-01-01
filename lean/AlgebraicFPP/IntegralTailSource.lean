import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralProjectedPair
import AlgebraicFPP.IntegralCoveredMinimum
import AlgebraicFPP.IntegralCutSupport
import AlgebraicFPP.SignatureTailSummand

/-! The retained representation together with the parameters of its lowest type. -/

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
  (h23 : ABPTV.Theorem23Statement P)
local notation "ec" => s.basis (basis₀)

local notation "Yt" => signatureChosenCompactDualBasis (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "Tt" => signatureChosenCompactCartanEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "Ct" => signatureStandardCompactCartan (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "Ht" => signatureChosenPositiveElement (Fin ε) (Fin δ)

/-- Both the compact and full Cartan restrictions are made on the same
representation. The noncompact Cartan direction, if present, is retained. -/
def IntegralTailSource (α : Weight a) (β : Weight b) (X : HC.{0} ρP.pair)
    (μ : CompactType A₀) (v : FullIndex a b ε δ → ℝ) : Prop :=
    ∃ (A : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A) (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A))
      (K₁ : ABPTV.CompactRealization A) (_ : PreconnectedSpace K₁.K)
      (P₁ : CartanPair A (l₀)) (R₁ : P₁.pairCoordinates.Presentation)
      (hP₁ : P₁.AdjointDefinedOverReal) (hθ₁ : P₁.theta = (θ₁))
      (D₁ : CompactWeightData P₁) (hD₁ : D₁.h = (Ct) P₁)
      (Y : HC.{0} R₁.pair) (τ : CompactType A) (p : D.h →ₗ[ℂ] D₁.h) (o : PlaneSigns r t ε δ),
      let f := o.basis ((Yt) P₁ D₁ hθ₁ hD₁)
      HasSignatureAction P₁ ∧ D₁.HasKillingNorm ∧
      D₁.positiveElement = (Ht) P₁ D₁ hθ₁ hD₁ ∧
      Nonempty (SpinTorus D₁ (Basis.ofEquivFun ((Tt) P₁ D₁ hθ₁ hD₁))) ∧
      (∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1) ∧
      Simple Y ∧ D₁.IsLowest (ABPTV.inCoordinates R₁ Y).coaction τ ∧
      D₁.IsHighestWeight τ (integralRows f (tailWeight α hr) (tailWeight β ht)) ∧ TailProjection (ec) f p hr ht ∧
      RetainedPositions D X μ (integralRows (ec) α β) h23 D₁ p (integralRows f (tailWeight α hr) (tailWeight β ht))
        hP₁ (ABPTV.inCoordinates R₁ Y) ∧
      (∃ T : PositiveCartan (ℂ ⊗[ℝ] l₀), T.HasRealInfinitesimalCharacter (ABPTV.inCoordinates R₁ Y).action) ∧
      ∃ V : RestrictedModule (ℂ ⊗[ℝ] l₀), V.IsMultiple (ABPTV.inCoordinates R₁ Y) ∧
        IntegralProjectedPair o V (fun i ↦ IntegralCut.values α β ε δ (tailSlots hr ht i))
          (fun i ↦ v (tailCoordinates hr ht i))

#check IntegralTailSource
end ClassicalFPP.SectionSix
