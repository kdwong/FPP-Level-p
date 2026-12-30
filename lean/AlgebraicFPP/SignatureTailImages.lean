import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureTailSummand
import AlgebraicFPP.SignatureFactorBorel
import AlgebraicFPP.SignatureRetainedSeries
import AlgebraicFPP.GeneratedCompactComponent

/-! Passage from the ordinary images of the actual retained constituent to Proposition 7.2. -/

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
local notation "x₀" => (fun i ↦ SectionSeven.contents α β ε δ (.inl i))
local notation "Z" => I.selectedLevi h23
local notation "Yt" => signatureChosenCompactDualBasis (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "Tt" => signatureChosenCompactCartanEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "Ct" => signatureStandardCompactCartan (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "Ht" => signatureChosenPositiveElement (Fin ε) (Fin δ)
variable {v : FullIndex a b ε δ → ℝ}
local notation "L₀" => SectionSeven.lines ((ε + δ) % 2) (SectionSeven.contents α β ε δ) v

/-- Ordinary principal series images on the retained factor with the
specified infinitesimal character and the specified spin type. -/
def TailSpinImages (α : Weight a) (β : Weight b)
    (ξ₀ : Dual ℂ Q.C.h) (v : FullIndex a b ε δ → ℝ) : Prop :=
  let L := SectionSeven.lines ((ε + δ) % 2) (SectionSeven.contents α β ε δ) v
  ∀ {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (P₁ : CartanPair A (l₀)) [R₁ : P₁.pairCoordinates.Presentation]
    (hθ₁ : P₁.theta = (θ₁)) (D₁ : CompactWeightData P₁) (hD₁ : D₁.h = (Ct) P₁)
    (K₁ : ABPTV.CompactRealization A) [PreconnectedSpace K₁.K] (hP₁ : P₁.AdjointDefinedOverReal)
    (Y : HC.{0} R₁.pair) (τ : CompactType A),
    HasSignatureAction P₁ → D₁.HasKillingNorm → D₁.positiveElement = (Ht) P₁ D₁ hθ₁ hD₁ →
    SpinTorus D₁ (Basis.ofEquivFun ((Tt) P₁ D₁ hθ₁ hD₁)) →
    (∀ u : ℂ ⊗[ℝ] A, u * u = u → u = 0 ∨ u = 1) →
    Simple Y → τ.Occurs (ABPTV.inCoordinates R₁ Y).coaction →
    D₁.IsHighestWeight τ (spinRows ((s.tail hr ht).basis ((Yt) P₁ D₁ hθ₁ hD₁)) 0 0) →
    HasTailCharacter P Q hr ht ξ₀ (ABPTV.inCoordinates R₁ Y).action →
    ∀ J, LineMotion L.d L.x J →
    RetainedSpinImages P₁ hθ₁ D₁ hD₁ (s.tail hr ht) K₁ hP₁ Y τ L.x J L.d α β

/-- The retained factor and its projection of the lowest type are
constructed from the selected inducing module and the spin torus. -/
theorem signature_retained_of_tail
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (R : SpinTorus D (Basis.ofEquivFun (coords)))
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (hm : r = zeroRank α β ε δ) (hn : t = zeroRank β α δ ε)
    (hμ : I.lowestType = μ) (hw : I.weight = spinRows (ec) α β)
    (hz : ¬ ∀ i, SectionSeven.contents α β ε δ i = 0)
    (hnz : 2 < Fintype.card (OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t)))
    (hg : C.compactGrading = C.projectedParameterCompactGrading
      (realCoordinateWeightMap (ec) (x₀)))
    (hparameterReal : (Z).parameter ∈ Q.C.rootSystem.rootSpan ℝ)
    (source : TailSpinImages P Q hr ht s α β (Z).parameter v) :
    OrientedZeroSeries (ec) X μ h23 α β ε δ v := by
  obtain ⟨P₁,R₁,hP₁,hθ₁,D₁,hD₁,Y,τ,p,hp₁,hN₁,hpos₁,⟨R⟩,hY,ho,hτ,tail,fac,hχ⟩ :=
    signature_tail_summand P hθ D Q C hD hr ht s h23 I K hp R hpos ha hb he hd hm hn
      hμ hw hz hnz hg
  letI := CompactFactor.finite_type (U₁)
  obtain ⟨K₁,hK₁⟩ := compact_component (U₁) K
  have h₁ := generated_connected (U₁)
  obtain ⟨B₁,_,_,Q₁,_,⟨C₁⟩⟩ :=
    signature_factor_borel P₁ hθ₁ D₁ hD₁ he hd hnz hN₁ hP₁ h₁
  exact signature_retained_series P₁ hθ₁ D₁ hD₁ (s.tail hr ht) K₁ C₁ hp₁ hN₁ R
    he hd hpos₁ ha hb hY ho (HasTailCharacter.real P Q hr ht hχ hparameterReal) hm hn p tail hτ fac
    (source P₁ hθ₁ D₁ hD₁ K₁ C₁.realAdjoint Y τ hp₁ hN₁ hpos₁ R h₁ hY ho hτ hχ)

end ClassicalFPP.SectionSix
