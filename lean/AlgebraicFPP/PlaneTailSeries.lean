import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRetainedSummand
import AlgebraicFPP.PlaneSignatureFamily
import AlgebraicFPP.SignatureTailImages
import AlgebraicFPP.PlaneFamilySeries

/-! Induction on the proper residual spin factor of Lemma 7.3. -/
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

variable {a b : ℕ}
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin a) (Fin 1) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin a) (Fin 1) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b)
  P D hθ hD


local notation "φ" => signaturePairedComplexificationEquiv (Fin 0) (Fin a) (Fin 1) (Fin b)

local notation "coords" => signatureChosenCompactCartanEquiv (Fin 0) (Fin a) (Fin 1) (Fin b) P D hθ hD

open SectionSeven
variable {α : Weight a} {β : Weight b} (R : Cut α β)
local notation "hr" => R.size
local notation "ht" => SectionFive.zeroLength_le β
local notation "l₀" => SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
local notation "j₀" => tailAxes (ε := 0) (δ := 1) hr ht
local notation "S₀" => Set.range (j₀)
local notation "θ₁" => signatureRealCartan (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
local notation "U₁" => summandTangents Q (φ) (S₀)
open CategoryTheory Langlands.LinearAlgebraicGroups SectionFour
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
  [IsKilling ℝ (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
  [Nonempty (OrthogonalCompactIndex (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
variable (s : PlaneSigns a b 0 1)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (h23 : ABPTV.Theorem23Statement P) (I : ABPTV.BottomLayerInput C X)
local notation "ec" => s.basis (basis₀)
local notation "Z" => C.selectedAtFineParameter I h23
local notation "Yt" => signatureChosenCompactDualBasis (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
local notation "Tt" => signatureChosenCompactCartanEquiv (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
local notation "Ct" => signatureStandardCompactCartan (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
local notation "Ht" => signatureChosenPositiveElement (Fin 0) (Fin 1)
variable {v : FullIndex a b 0 1 → ℝ}
variable {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}

def TailPlaneInputs (ξ₀ : Dual ℂ Q.C.h)
    (x : Fin (rank α β) → ℝ) (h : ℝ) (j : Fin (rank α β)) : Prop :=
  ∀ {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (P₁ : CartanPair A (l₀)) [R₁ : P₁.pairCoordinates.Presentation]
    (hθ₁ : P₁.theta = (θ₁)) (D₁ : CompactWeightData P₁) (hD₁ : D₁.h = (Ct) P₁)
    (K₁ : ABPTV.CompactRealization A) [PreconnectedSpace K₁.K] (hP₁ : P₁.AdjointDefinedOverReal)
    (Y : HC.{0} R₁.pair) (τ : CompactType A),
    HasSignatureAction P₁ → D₁.HasKillingNorm → D₁.positiveElement = (Ht) P₁ D₁ hθ₁ hD₁ →
    SpinTorus D₁ (Basis.ofEquivFun ((Tt) P₁ D₁ hθ₁ hD₁)) →
    (∀ u : ℂ ⊗[ℝ] A, u * u = u → u = 0 ∨ u = 1) →
    Simple Y → τ.Occurs (ABPTV.inCoordinates R₁ Y).coaction →
    D₁.IsHighestWeight τ (R.initial ((s.tail hr ht).basis ((Yt) P₁ D₁ hθ₁ hD₁))) →
    ChosenSpinFactor P Q hr ht α β s ξ₀ (P₁.pairCoordinatesConjugation hP₁) (ABPTV.inCoordinates R₁ Y) →
    HasTailCharacter P Q hr ht ξ₀ (ABPTV.inCoordinates R₁ Y).action →
    ABPTV.HermitianCriterionStatement.{0,0,0} P₁ ∧
    PlaneInductionInputs R P₁ hθ₁ D₁ hD₁ K₁ (s.tail hr ht) Y x h j τ

theorem proper_plane_series
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (T : SpinTorus D (Basis.ofEquivFun (coords)))
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD)
    (hμ : I.lowestType = μ) (hw : I.weight = spinRows (ec) α β)
    (hx : ∀ i, (ec) (.inl i) C.compactGrading = 0 ↔ a - rank α β ≤ i.val)
    (hy : ∀ i, (ec) (.inr i) C.compactGrading = 0 ↔ b - zeroLength β ≤ i.val)
    (hparameterReal : (Z).parameter ∈ Q.C.rootSystem.rootSpan ℝ)
    (pr : Parameters R v x) (gap : Exceptional (SectionSeven.contents α β 0 1) v h)
    (hj : Selected R x h j)
    (source : TailPlaneInputs P Q R s (Z).parameter x h j) :
    PlaneSeries (ec) X μ h23 R x h j := by
  obtain ⟨P₁,R₁,hP₁,hθ₁,D₁,hD₁,Y,τ,p,hp₁,hN₁,hpos₁,⟨T₁⟩,hY,ho,hτ,tail,fac,chosen,hχ⟩ :=
    retained_spin_summand P hθ D Q C hD hr ht s h23 I K hp T hpos hμ hw hx hy
  rw [show tailWeight β ht = 0 from SectionFive.zero_tailWeight R.odd] at hτ fac
  letI := CompactFactor.finite_type (U₁)
  obtain ⟨K₁,hK₁⟩ := compact_component (U₁) K
  have h₁ := generated_connected (U₁)
  letI : MeasurableSpace K₁.K := borel _
  letI : BorelSpace K₁.K := ⟨rfl⟩
  obtain ⟨h24,ind⟩ := source P₁ hθ₁ D₁ hD₁ K₁ hP₁ Y τ hp₁ hN₁ hpos₁ T₁ h₁ hY ho hτ chosen hχ
  obtain ⟨τ',hτ',S,J,F,hJ⟩ :=
    mixed_signature_family R P₁ hθ₁ D₁ hD₁ hpos₁ h₁ hp₁ K₁ (s.tail hr ht) Y T₁ hN₁
      pr gap hj hP₁ h24 hτ hY ho (HasTailCharacter.real P Q hr ht hχ hparameterReal) ind
  exact PlaneFamily.retained_series F hJ tail hτ hτ' hP₁ fac

#print axioms proper_plane_series
end ClassicalFPP.SectionSix
