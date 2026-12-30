import AlgebraicFPP.SignatureTailCharacter
import AlgebraicFPP.SignatureTailWeights
import AlgebraicFPP.SignatureTailHighest
import AlgebraicFPP.SignatureSpinKernel
import AlgebraicFPP.SignatureSpinTailWeight

/-! The spin constituent on the last orthogonal rows of the selected inducing module. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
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

/-- For nonzero projected content, the zero block is an actual real
orthogonal factor of a compact covering of the Levi. Its module contains
the zero-row spin type and has the restricted normalized parameter. -/
theorem signature_tail_summand
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (R : SpinTorus D (Basis.ofEquivFun (coords)))
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (hm : r = zeroRank α β ε δ) (hn : t = zeroRank β α δ ε)
    (hμ : I.lowestType = μ) (hw : I.weight = spinRows (ec) α β)
    (hz : ¬ ∀ i, SectionSeven.contents α β ε δ i = 0)
    (hnz : 2 < Fintype.card (OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t)))
    (hg : C.compactGrading = C.projectedParameterCompactGrading
      (realCoordinateWeightMap (ec) (x₀))) :
    ∃ (P₁ : CartanPair (A₁) (l₀)) (R₁ : P₁.pairCoordinates.Presentation)
      (hP₁ : P₁.AdjointDefinedOverReal) (hθ₁ : P₁.theta = (θ₁))
      (D₁ : CompactWeightData P₁) (hD₁ : D₁.h = (Ct) P₁)
      (Y : HC.{0} R₁.pair) (τ : CompactType (A₁)) (p : D.h →ₗ[ℂ] D₁.h),
      let f := (s.tail hr ht).basis ((Yt) P₁ D₁ hθ₁ hD₁)
      HasSignatureAction P₁ ∧ D₁.HasKillingNorm ∧
      D₁.positiveElement = (Ht) P₁ D₁ hθ₁ hD₁ ∧
      Nonempty (SpinTorus D₁ (Basis.ofEquivFun ((Tt) P₁ D₁ hθ₁ hD₁))) ∧
      Simple Y ∧ τ.Occurs (ABPTV.inCoordinates R₁ Y).coaction ∧
      D₁.IsHighestWeight τ (spinRows f 0 0) ∧ TailProjection (ec) f p hr ht ∧
      CoveredFactor D X μ (spinRows (ec) α β) h23 D₁ p (spinRows f 0 0)
        (P₁.pairCoordinatesConjugation hP₁) (ABPTV.inCoordinates R₁ Y) ∧
      HasTailCharacter P Q hr ht (Z).parameter (ABPTV.inCoordinates R₁ Y).action := by
  have hs := signature_spin_support P hθ D Q C hD hr ht s ha hb he hd hm hn hz hnz hg
  have hk := signature_spin_kernel P hθ D Q C hD hr ht s ha hb he hd hm hn hs
  obtain ⟨e,P₁,R₁,hP₁,N,R₂,γ₂,k₂,Y,W,M,hY,hW,_,hθ₁,hL,hj,hM,hi,hp₁⟩ :=
    signature_tail_product P hθ D Q C hD hr ht K hp hk (Z).inducing
      (Z).irreducible (Z).harishChandra
  obtain ⟨D₁,hD₁,p,hpos₁,hN₁,hR,tail,hp'⟩ :=
    signature_tail_weights P hθ D Q hD hr ht s K R P₁ hθ₁ e hj hM
  let f := (s.tail hr ht).basis ((Yt) P₁ D₁ hθ₁ hD₁)
  have hwt := signature_spin_tail_weight P hr ht P₁ hθ D hD hθ₁ D₁ hD₁ C s
    ha hb he hd hm hn hs h23 I hw
  have k₁ := real_family (compact K (U₁)) (P₁.pairCoordinatesConjugation hP₁) rfl
  obtain ⟨⟨τ,ho,hτ⟩,fac⟩ :=
    signature_tail_highest P hr ht P₁ hθ D hD hθ₁ D₁ hD₁ C h23 I hμ hw M k₁ k₂ hW
      e hL hM p hp' hpos hpos₁ hN₁ (generated_connected (U₁)) (generated_connected (U₂))
      hi (spinRows f 0 0) hwt
  refine ⟨P₁,R₁,hP₁,hθ₁,D₁,hD₁,Y,τ,p,hp₁,hN₁,hpos₁,hR,hY,ho,hτ,tail,fac,?_⟩
  apply signature_tail_character P Q hr ht M hW (Z).character
  intro x
  rw [hL]
  exact (congrArg (fun y ↦ ((φ) y).val.submatrix (j₀) (j₀)) (add_zero (e x).val)).trans (hM x)

end ClassicalFPP.SectionSix
