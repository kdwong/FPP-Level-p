import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralChosenFactor
import AlgebraicFPP.PlaneOrthogonalFactor
import AlgebraicFPP.SignatureTailSummand
import AlgebraicFPP.Symplectic.SelectedParameter

/-! The integral constituent on the last orthogonal rows of the selected inducing module. -/

set_option Elab.async false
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
local notation "Z" => I.selectedLevi h23
local notation "Yt" => signatureChosenCompactDualBasis (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "Tt" => signatureChosenCompactCartanEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "Ct" => signatureStandardCompactCartan (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "Ht" => signatureChosenPositiveElement (Fin ε) (Fin δ)

/-- When the vanishing coordinates of the grading form the tails in both rows,
the corresponding simple factor has the two original tails as its compact weight. -/
theorem retained_integral_factor
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (R : SpinTorus D (Basis.ofEquivFun (coords)))
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hμ : I.lowestType = μ) (hw : I.weight = integralRows (ec) α β)
    (hx : ∀ i, (ec) (.inl i) C.compactGrading = 0 ↔ a - r ≤ i.val)
    (hy : ∀ i, (ec) (.inr i) C.compactGrading = 0 ↔ b - t ≤ i.val) :
    ∃ (P₁ : CartanPair (A₁) (l₀)) (R₁ : P₁.pairCoordinates.Presentation)
      (hP₁ : P₁.AdjointDefinedOverReal) (hθ₁ : P₁.theta = (θ₁))
      (D₁ : CompactWeightData P₁) (hD₁ : D₁.h = (Ct) P₁)
      (Y : HC.{0} R₁.pair) (τ : CompactType (A₁)) (p : D.h →ₗ[ℂ] D₁.h),
      let f := (s.tail hr ht).basis ((Yt) P₁ D₁ hθ₁ hD₁)
      HasSignatureAction P₁ ∧ D₁.HasKillingNorm ∧
      D₁.positiveElement = (Ht) P₁ D₁ hθ₁ hD₁ ∧
      Nonempty (SpinTorus D₁ (Basis.ofEquivFun ((Tt) P₁ D₁ hθ₁ hD₁))) ∧
      Simple Y ∧ τ.Occurs (ABPTV.inCoordinates R₁ Y).coaction ∧
      D₁.IsHighestWeight τ (integralRows f (tailWeight α hr) (tailWeight β ht)) ∧ TailProjection (ec) f p hr ht ∧
      CoveredFactor D X μ (integralRows (ec) α β) h23 D₁ p (integralRows f (tailWeight α hr) (tailWeight β ht))
        (P₁.pairCoordinatesConjugation hP₁) (ABPTV.inCoordinates R₁ Y) ∧
      IsOrthogonalFactor P Q hr ht (Z).inducing
        (P₁.pairCoordinatesConjugation hP₁) (ABPTV.inCoordinates R₁ Y) ∧
      ChosenIntegralFactor P Q hr ht α β s (C.fineParameter I h23 - Q.rhoU)
        (P₁.pairCoordinatesConjugation hP₁) (ABPTV.inCoordinates R₁ Y) ∧
      HasTailCharacter P Q hr ht (C.fineParameter I h23 - Q.rhoU) (ABPTV.inCoordinates R₁ Y).action := by
  have hk := signature_tail_kernel P hθ D Q C hD hr ht s hx hy
  have hs : ∀ i, (ec) (tailSlots hr ht i) C.compactGrading = 0 := by
    rintro (i|i)
    · apply (hx (tailIndex hr i)).mpr
      change a - r ≤ a - r + i.val
      omega
    · apply (hy (tailIndex ht i)).mpr
      change b - t ≤ b - t + i.val
      omega
  obtain ⟨e,P₁,R₁,hP₁,N,R₂,γ₂,k₂,Y,W,M,hY,hW,_,hθ₁,hL,hj,hM,hi,hp₁⟩ :=
    signature_tail_product P hθ D Q C hD hr ht K hp hk (Z).inducing
      (Z).irreducible (Z).harishChandra
  obtain ⟨D₁,hD₁,p,hpos₁,hN₁,hR,tail,hp'⟩ :=
    signature_tail_weights P hθ D Q hD hr ht s K R P₁ hθ₁ e hj hM
  let f := (s.tail hr ht).basis ((Yt) P₁ D₁ hθ₁ hD₁)
  have hwt := integral_retained_tail_weight P hr ht P₁ hθ D hD hθ₁ D₁ hD₁ C s
    hs h23 I hw
  have k₁ := real_family (compact K (U₁)) (P₁.pairCoordinatesConjugation hP₁) rfl
  obtain ⟨⟨τ,ho,hτ⟩,fac⟩ :=
    signature_tail_highest P hr ht P₁ hθ D hD hθ₁ D₁ hD₁ C h23 I hμ hw M k₁ k₂ hW
      e hL hM p hp' hpos hpos₁ hN₁ (generated_connected (U₁)) (generated_connected (U₂))
      hi (integralRows f (tailWeight α hr) (tailWeight β ht)) hwt
  refine ⟨P₁,R₁,hP₁,hθ₁,D₁,hD₁,Y,τ,p,hp₁,hN₁,hpos₁,hR,hY,ho,hτ,tail,fac,
    .intro M e hL hM,.of_selected hθ D C hD I h23 hw rfl M hW e hL hM,?_⟩
  apply signature_tail_character P Q hr ht M hW (C.selected_fine_character I h23)
  intro x
  rw [hL]
  exact (congrArg (fun y ↦ ((φ) y).val.submatrix (j₀) (j₀)) (add_zero (e x).val)).trans (hM x)

theorem retained_integral_summand
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (R : SpinTorus D (Basis.ofEquivFun (coords)))
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hμ : I.lowestType = μ) (hw : I.weight = integralRows (ec) α β)
    (hx : ∀ i, (ec) (.inl i) C.compactGrading = 0 ↔ a - r ≤ i.val)
    (hy : ∀ i, (ec) (.inr i) C.compactGrading = 0 ↔ b - t ≤ i.val) :
    ∃ (P₁ : CartanPair (A₁) (l₀)) (R₁ : P₁.pairCoordinates.Presentation)
      (hP₁ : P₁.AdjointDefinedOverReal) (hθ₁ : P₁.theta = (θ₁))
      (D₁ : CompactWeightData P₁) (hD₁ : D₁.h = (Ct) P₁)
      (Y : HC.{0} R₁.pair) (τ : CompactType (A₁)) (p : D.h →ₗ[ℂ] D₁.h),
      let f := (s.tail hr ht).basis ((Yt) P₁ D₁ hθ₁ hD₁)
      HasSignatureAction P₁ ∧ D₁.HasKillingNorm ∧
      D₁.positiveElement = (Ht) P₁ D₁ hθ₁ hD₁ ∧
      Nonempty (SpinTorus D₁ (Basis.ofEquivFun ((Tt) P₁ D₁ hθ₁ hD₁))) ∧
      Simple Y ∧ τ.Occurs (ABPTV.inCoordinates R₁ Y).coaction ∧
      D₁.IsHighestWeight τ (integralRows f (tailWeight α hr) (tailWeight β ht)) ∧ TailProjection (ec) f p hr ht ∧
      CoveredFactor D X μ (integralRows (ec) α β) h23 D₁ p (integralRows f (tailWeight α hr) (tailWeight β ht))
        (P₁.pairCoordinatesConjugation hP₁) (ABPTV.inCoordinates R₁ Y) ∧
      ChosenIntegralFactor P Q hr ht α β s (C.fineParameter I h23 - Q.rhoU)
        (P₁.pairCoordinatesConjugation hP₁) (ABPTV.inCoordinates R₁ Y) ∧
      HasTailCharacter P Q hr ht (C.fineParameter I h23 - Q.rhoU) (ABPTV.inCoordinates R₁ Y).action := by
  obtain ⟨P₁,R₁,hP₁,hθ₁,D₁,hD₁,Y,τ,p,hp₁,hN₁,hpos₁,hR,hY,ho,hτ,tail,fac,_,chosen,hχ⟩ :=
    retained_integral_factor P hθ D Q C hD hr ht s h23 I K hp R hpos hμ hw hx hy
  exact ⟨P₁,R₁,hP₁,hθ₁,D₁,hD₁,Y,τ,p,hp₁,hN₁,hpos₁,hR,hY,ho,hτ,tail,fac,chosen,hχ⟩

#print axioms retained_integral_factor
#print axioms retained_integral_summand
end ClassicalFPP.SectionSix
