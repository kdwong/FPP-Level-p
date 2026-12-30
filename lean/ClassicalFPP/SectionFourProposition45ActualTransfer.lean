import Batteries.Tactic.OpenPrivate
import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourProposition45SignRay

/-! Transfer from the central summand and its reflected datum. -/

noncomputable section
open Langlands.HarishChandra

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open Representation UniversalEnvelopingAlgebra
open MeasureTheory
open AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped TensorProduct ComplexConjugate MonoidAlgebra InnerProductSpace

set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

open private centralDual_preserves_real_gap from ClassicalFPP.SectionFourProposition45DualCharacter

set_option allowUnsafeReducibility true in
attribute [local reducible] originalNativeCompactWeightData
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option cleanup.letToHave false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

open scoped MovingSignInstances

local notation "v₀" => signDeformationOrigin

attribute [local instance 100] LieRing.ofAssociativeRing

section Transfer
open SectionThree
variable {m : ℕ}
local notation "P₀" => originalSymplecticCartanPair (m + 1)
local notation "D₀" => originalNativeCompactWeightData (m + 1)
local notation "ω" => originalNativeCompactWeight (m + 1)
set_option maxHeartbeats 1000000 in
/-- The last step of Proposition 4.5. The ambient occurrence is the one
obtained from `moving_sign_ambient_of_lemma44`, and the residual signs are
the conclusion of the appropriate ordinary ray above. -/
theorem moving_sign_ambient_of_residual_witness
    {B A₂ g₂ K₁ K₂ : Type} [CommRing B] [HopfAlgebra ℂ B]
    [CommRing A₂] [HopfAlgebra ℝ A₂] [LieRing g₂] [LieAlgebra ℂ g₂]
    [Group K₁] [TopologicalSpace K₁] [IsTopologicalGroup K₁] [T2Space K₁] [CompactSpace K₁]
    [MeasurableSpace K₁] [BorelSpace K₁]
    [Group K₂] [TopologicalSpace K₂] [IsTopologicalGroup K₂] [T2Space K₂] [CompactSpace K₂]
    [MeasurableSpace K₂] [BorelSpace K₂]
    {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation] {γ₂ : PairConjugation P₂}
    {Q : ProperThetaStableParabolic (P₀) B} [Q.ambientPair.Presentation] {C : BottomLayerCartan (D₀) Q}
    {X : HC.{0} (splitSymplecticPresentation (m + 1)).pair} (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (P₀))
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (m + 1)) X) (hH : H.Nondegenerate)
    (b : (I.selectedLevi h23).LeviForm) (hb : b.toForm.Nondegenerate)
    (μ : Fin (m + 1) → ℤ) (hμ : I.weight = ω (fun i ↦ (μ i : ℂ)))
    {η τ₀ : Fin (centralRank μ) → ℤ} (hAmbient : SignAmbientOccurrence μ η τ₀)
    (Y : Representations.{0} (originalSymplecticCartanPair (centralRank μ)).pairCoordinates)
    (W : Representations.{0} P₂)
    (L : LeviProductPresentation (Q.leviPairConjugation C.realAdjoint)
      (originalSymplecticPairConjugation (centralRank μ)) γ₂ (I.selectedLevi h23).inducing Y W)
    (hY : Y.IsIrreducible) (hYadm : HasFiniteMultiplicities Y.coaction) (hW : W.IsIrreducible)
    (ε₁ : K₁ →* WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (centralRank μ)) →ₐ[ℂ] ℂ))
    (hsep₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hc₁ : ∀ a, Continuous fun k ↦ (ε₁ k).ofConv a)
    (hr₁ : ∀ k, (originalSymplecticPairConjugation (centralRank μ)).coordinate.point (ε₁ k) = ε₁ k)
    (ε₂ : K₂ →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hsep₂ : SeparatingPointFamily fun k ↦ (ε₂ k).ofConv)
    (hc₂ : ∀ a, Continuous fun k ↦ (ε₂ k).ofConv a)
    (hr₂ : ∀ k, γ₂.coordinate.point (ε₂ k) = ε₂ k)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra (centralRank μ)))
    (σ : CompactType A₂) (hσ : σ.Occurs W.coaction)
    (δp τp : CompactType (compactSymplecticCoordinateAlgebra (centralRank μ) ⊗[ℝ] A₂))
    (hδp : IsRationalProductCompactType δ σ δp) (hτp : IsRationalProductCompactType τ σ τp)
    (δmap : letI := (I.selectedLevi h23).lowestType.action
      letI := (productLeviCompactType L.coordinates δp).action
      TauCeti.Comodule.Hom ℂ B (Fin (I.selectedLevi h23).lowestType.dim → ℂ)
        (Fin (productLeviCompactType L.coordinates δp).dim → ℂ))
    (hδmap : letI := (I.selectedLevi h23).lowestType.action
      letI := (productLeviCompactType L.coordinates δp).action
      Function.Surjective δmap)
    (hτweight : C.IsLeviHighestWeight (productLeviCompactType L.coordinates τp)
      ((I.selectedLevi h23).lowestWeight +
        Sub.sub («α» := C.Weight) (ω (fun i ↦ (Classical.choose hAmbient i : ℂ))) I.weight))
    (hres : MovingSignResidualSigns Y δ τ) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (m + 1)) (D₀) X) := by
  obtain ⟨F, _, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hres
  exact moving_sign_first_level_of_residual_signs I h23 H hH b hb μ hμ hAmbient Y W L hY hYadm hW
    ε₁ hsep₁ hc₁ hr₁ ε₂ hsep₂ hc₂ hr₂ F δ τ σ hσ δp τp hδp hτp δmap hδmap hτweight u v hu hv

/-- The spectral hypotheses and prescribed realization at zero give
the bounded central datum used in the deformation. Lemma 4.4 supplies
the ambient occurrence, and the two signs transfer through the given
bottom layer. -/
theorem proposition45_moving_sign
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    {B A₂ g₂ K₁ K₂ : Type} [CommRing B] [HopfAlgebra ℂ B]

    [CommRing A₂] [HopfAlgebra ℝ A₂] [LieRing g₂] [LieAlgebra ℂ g₂]
    [Group K₁] [TopologicalSpace K₁] [IsTopologicalGroup K₁] [T2Space K₁] [CompactSpace K₁]
    [MeasurableSpace K₁] [BorelSpace K₁]
    [Group K₂] [TopologicalSpace K₂] [IsTopologicalGroup K₂] [T2Space K₂] [CompactSpace K₂]
    [MeasurableSpace K₂] [BorelSpace K₂]
    {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation] {γ₂ : PairConjugation P₂}
    {Q : ProperThetaStableParabolic (P₀) B} [Q.ambientPair.Presentation] {C : BottomLayerCartan (D₀) Q}
    {X : HC.{0} (splitSymplecticPresentation (m + 1)).pair} (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (P₀))
    (h44 : Lemma44Statement) (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (m + 1)) X) (hH : H.Nondegenerate)
    (F : (I.selectedLevi h23).LeviForm) (hF : F.toForm.Nondegenerate)
    (μ : Fin (m + 1) → ℤ) (hμ : I.weight = ω (fun i ↦ (μ i : ℂ))) (hdom : Antitone μ)
    {s j b : ℕ} (hj : 0 < j) (η : Fin (centralRank μ) → ℤ) (hη : Antitone η)
    (horient : η = centralWeight μ ∨ η = dualWeight (centralWeight μ))
    (hlen : 2 * s + j + b = centralRank μ)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (Y : HC.{0} (splitSymplecticPresentation (centralRank μ)).pair)
    (W : Representations.{0} P₂)
    (L : LeviProductPresentation (Q.leviPairConjugation C.realAdjoint)
      (originalSymplecticPairConjugation (centralRank μ)) γ₂ (I.selectedLevi h23).inducing (ABPTV.inCoordinates (splitSymplecticPresentation (centralRank μ)) Y) W)
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation (centralRank μ)) Y).IsIrreducible) (hW : W.IsIrreducible)
    (ε₁ : K₁ →* WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (centralRank μ)) →ₐ[ℂ] ℂ))
    (hsep₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hc₁ : ∀ a, Continuous fun k ↦ (ε₁ k).ofConv a)
    (hr₁ : ∀ k, (originalSymplecticPairConjugation (centralRank μ)).coordinate.point (ε₁ k) = ε₁ k)
    (ε₂ : K₂ →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hsep₂ : SeparatingPointFamily fun k ↦ (ε₂ k).ofConv)
    (hc₂ : ∀ a, Continuous fun k ↦ (ε₂ k).ofConv a)
    (hr₂ : ∀ k, γ₂.coordinate.point (ε₂ k) = ε₂ k)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra (centralRank μ)))
    (hδLowest : (originalNativeCompactWeightData (centralRank μ)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (centralRank μ)) Y).coaction δ)
    (hδ : (originalNativeCompactWeightData (centralRank μ)).IsHighestWeight δ
      (originalNativeCompactWeight (centralRank μ) (fun i ↦ (η i : ℂ))))
    (hτ : (originalNativeCompactWeightData (centralRank μ)).IsHighestWeight τ
      (originalNativeCompactWeight (centralRank μ) (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (σ : CompactType A₂) (hσ : σ.Occurs W.coaction)
    (δp τp : CompactType (compactSymplecticCoordinateAlgebra (centralRank μ) ⊗[ℝ] A₂))
    (hδp : IsRationalProductCompactType δ σ δp) (hτp : IsRationalProductCompactType τ σ τp)
    (δmap : letI := (I.selectedLevi h23).lowestType.action
      letI := (productLeviCompactType L.coordinates δp).action
      TauCeti.Comodule.Hom ℂ B (Fin (I.selectedLevi h23).lowestType.dim → ℂ)
        (Fin (productLeviCompactType L.coordinates δp).dim → ℂ))
    (hδmap : letI := (I.selectedLevi h23).lowestType.action
      letI := (productLeviCompactType L.coordinates δp).action
      Function.Surjective δmap)
    (hτweight : ∀ hA : SignAmbientOccurrence μ η (signDetectingWeight s j b),
      C.IsLeviHighestWeight (productLeviCompactType L.coordinates τp)
        ((I.selectedLevi h23).lowestWeight +
          Sub.sub («α» := C.Weight) (ω (fun i ↦ (Classical.choose hA i : ℂ))) I.weight))
    (ℓ h : ℝ) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h)
    (h23c : ABPTV.Theorem23Statement (originalSymplecticCartanPair (centralRank μ)))
    (Λ : Module.Dual ℂ (originalNativeFullCartan (centralRank μ)))
    (hΛ : HasInfinitesimalCharacter Y.obj.lieAction
      ((originalLowestPositiveCartan (centralRank μ) η hη).centralCharacter Λ))
    (hΛreal : ∀ k, ((originalNativeFullWeightBasis (centralRank μ)).repr Λ k).im = 0)
    (hΛgap : ∀ k, |((originalNativeFullWeightBasis (centralRank μ)).repr Λ k).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis (centralRank μ)).repr Λ k).re|)
    {start : MovingSignInitialQuotient (ABPTV.inCoordinates (splitSymplecticPresentation (centralRank μ)) Y)}
    (hinit : CentralMovingSignInitialDatum η hη hlen hform Y h23c δ hY hδLowest hδ Λ h start)
    (hhalf : CentralFineRestoredHalfBound η hη hlen hform Y h23c δ hY hδLowest hδ ℓ) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (m + 1)) (D₀) X) := by
  obtain ⟨_, hupper, hlower⟩ := h44 (m + 1) μ hdom
  have hA := sign_ambient_occurrence μ hdom η hj hlen hform horient hupper hlower
  have hCut := centralMovingSignDatum_of_spectral_cut η hη hlen hform Y h23c δ hY hδLowest hδ
    Λ hΛ hΛreal hΛgap hinit hhalf
  have hres := moving_sign_residual_of_central_datum
    (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) η hη hlen hform hj (ABPTV.inCoordinates (splitSymplecticPresentation (centralRank μ)) Y) δ τ
    hδLowest hδ hτ ℓ h hℓ hgap hCut
  exact moving_sign_ambient_of_residual_witness I h23 H hH F hF μ hμ hA (ABPTV.inCoordinates (splitSymplecticPresentation (centralRank μ)) Y) W L
    hY (ABPTV.admissible (splitSymplecticPresentation (centralRank μ)) Y) hW
    ε₁ hsep₁ hc₁ hr₁ ε₂ hsep₂ hc₂ hr₂ δ τ σ hσ δp τp hδp hτp δmap hδmap (hτweight hA) hres

end Transfer

/-- The original compact type for the reflected orientation corresponds
under compact duality to the same detecting highest weight. -/
theorem signDetectingType_highest_after_reflection {r s j b : ℕ}
    (τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (h : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (dualWeight (signDetectingWeight s j b) i : ℂ)))) :
    (originalNativeCompactWeightData r).IsHighestWeight (centralDualCompactType τ)
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight s j b i : ℂ))) := by
  simpa only [dualWeight, Fin.rev_rev, neg_neg] using
    centralDualCompact_highest_integral r τ (dualWeight (signDetectingWeight s j b)) h

section ActualCentralTransfer

variable {m : ℕ}
local notation "n" => m + 1
variable (μ : Fin (m + 1) → ℤ) (hμ : Antitone μ) (hf : signedContent μ ≠ 0)
  (hc : centralContentValue ∘ signedContent μ ≠ 0)
local notation "c" => centralContentValue ∘ signedContent μ
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "r" => Finset.card (contentLevelIndexSet c 0)
local notation "a" => zeroContentProductAxes c
local notation "d₀" => c ∘ Equiv.symm a ∘ Sum.inr
local notation "h₀" => zeroContentProductAxes_zero_grading c
local notation "η" => centralContentFactorWeight μ
local notation "hη" => centralContentFactorWeight_antitone μ hμ
local notation "ω" => originalNativeCompactWeight n
local notation "ωμ" => ω (fun i ↦ (μ i : ℂ))
local notation "α" => ω (fun i ↦ (signedContent μ i : ℂ))
local notation "Qf" => originalContentParabolic n μ hμ hf
local notation "Cf" => originalContentBottomLayerCartan n μ hμ hf

variable {X : HC.{0} (splitSymplecticPresentation (m + 1)).pair}
  (δa : CompactType (compactSymplecticCoordinateAlgebra (m + 1))) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (m + 1)) X).IsIrreducible)
  (hδa : (originalNativeCompactWeightData (m + 1)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (m + 1)) X).coaction δa) (hμa : (originalNativeCompactWeightData (m + 1)).IsHighestWeight δa
    (originalNativeCompactWeight (m + 1) (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (m + 1)))
local notation "I" => centralContentBottomLayerInput n μ hμ hc X δa hX hδa hμa
local notation "Z" => ABPTV.BottomLayerInput.selectedLevi I h23
variable (S : CentralContentSelectedFactors μ hμ hc
    ((centralContentBottomLayerInput (m + 1) μ hμ hc X δa hX hδa hμa).selectedLevi h23))
  (L : CentralCutLowestProduct μ hμ hc δa hX hδa hμa h23 S)
local notation "Y" => zeroGradeObject d₀ h₀ S.W S.W_harishChandra
local notation "δ" => zeroGradeCompactType d₀ h₀ L.central
local notation "hY" => zeroGradeObject_irreducible d₀ h₀ S.W S.W_harishChandra S.W_irreducible

/-- The moving-sign contradiction for the actual selected central
factor in the direct orientation. The spectral bounds are supplied in
ambient coordinates, and the quotient at zero is the prescribed one. -/
theorem proposition45_moving_sign_actual_central_cut
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (h44 : Lemma44Statement)
    (h23c : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (m + 1)) X) (hH : H.Nondegenerate)
    (Zf : ABPTV.CorrespondingLeviDatum Cf X ωμ α)
    {s j b : ℕ} (hj : 0 < j) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hΛ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hΛreal : ∀ i, ((originalNativeFullWeightBasis n).repr Λ i).im = 0)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
    (hgap : ∀ i, |((originalNativeFullWeightBasis n).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis n).repr Λ i).re|)
    (hlow : ∀ i, |signedContent μ i| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr (Zf.parameter + (Qf).rhoU) i).re| ≤ ℓ)
    {start : MovingSignInitialQuotient (Y).obj}
    (hinit : CentralMovingSignInitialDatum η hη hlen hform Y h23c δ hY L.lowestCentral L.highestCentral
      (zeroFactorFullParameter c (Zf.parameter + (Qf).rhoU)) h start) :
    ∃ hA : SignAmbientOccurrence μ (centralWeight μ) (signDetectingWeight s j b),
      MovingSignRayFrom start δ τ ∧ SignAmbientTypeOccurs X μ hA ∧
        IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (m + 1)) D X) := by
  have hrank := centralContentValue_zero_card μ
  have hlen' : 2 * s + j + b = centralRank μ := hlen.trans hrank
  have hform' (i : Fin (centralRank μ)) : centralWeight μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
    simpa [centralContentFactorWeight, Function.comp_apply] using hform (Fin.cast hrank.symm i)
  obtain ⟨_, hupper, hlower⟩ := h44 n μ hμ
  have hA := sign_ambient_occurrence μ hμ (centralWeight μ) hj hlen' hform' (Or.inl rfl) hupper hlower
  have hRay := moving_sign_ray_of_selected_central_cut
    (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) μ hμ hf hc Z S h23 h23c
    δa hX hδa hμa Zf hj hlen hform δ τ hY L.lowestCentral L.highestCentral hτ Λ hΛ hΛreal hℓ hwidth hgap hlow hinit
  refine ⟨hA, hRay, moving_sign_first_level_of_actual_central_factor
    μ hμ hc δa hX hδa hμa h23 S L H hH hA τ ?_ hRay.residualSigns⟩
  rw [signAmbientOccurrence_direct_central_row μ hμ hj hlen hform hA]
  exact hτ

/-- The final transfer in the dual orientation. The residual forms and
compact types here are on the original central module. The horizontal
strip is the dual of the oriented detecting strip. -/
theorem proposition45_moving_sign_reflected_transfer
    (h44 : Lemma44Statement) (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (m + 1)) X) (hH : H.Nondegenerate)
    {s j b : ℕ} (hj : 0 < j) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, dualWeight η i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (dualWeight (signDetectingWeight s j b) i : ℂ))))
    {start : MovingSignInitialQuotient ((centralDualFunctor r).obj (Y).obj)}
    (hRay : MovingSignRayFrom start (centralDualCompactType δ) (centralDualCompactType τ)) :
    ∃ hA : SignAmbientOccurrence μ (dualWeight (centralWeight μ)) (signDetectingWeight s j b),
      SignAmbientTypeOccurs X μ hA ∧ IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (m + 1)) D X) := by
  have e := centralContentValue_zero_card μ
  have hlen' : 2 * s + j + b = centralRank μ := hlen.trans e
  have hform' (i : Fin (centralRank μ)) : dualWeight (centralWeight μ) i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
    have hrev := (Fin.cast_rev i e.symm).symm
    simpa only [dualWeight, hrev, centralContentFactorWeight, Function.comp_apply, Fin.cast_cast,
      Fin.cast_eq_self, Fin.val_cast] using hform (Fin.cast e.symm i)
  obtain ⟨_, hupper, hlower⟩ := h44 n μ hμ
  have hA := sign_ambient_occurrence μ hμ (dualWeight (centralWeight μ))
    hj hlen' hform' (Or.inr rfl) hupper hlower
  refine ⟨hA, moving_sign_first_level_of_actual_central_factor
    μ hμ hc δa hX hδa hμa h23 S L H hH hA τ ?_ (centralDual_reflectedSigns hRay.residualSigns)⟩
  rw [signAmbientOccurrence_reflected_central_row μ hμ hj hlen hform hA]
  exact hτ

local notation "ηᵈ" => dualWeight η
local notation "hηᵈ" => dualWeight_antitone η hη
local notation "Yᵈ" => centralDualObject r Y
local notation "δᵈ" => centralDualCompactType δ
local notation "hYᵈ" => centralDualObject_irreducible r Y hY
local notation "hδᵈ" => centralDualHC_lowest r Y δ L.lowestCentral
local notation "hwtᵈ" => centralDualCompact_highest_integral r δ η L.highestCentral
local notation "Dᵣ" => originalNativeCompactWeightData r
local notation "ωᵣ" => originalNativeCompactWeight r

private theorem centralCut_reflected_signedContent_ne_zero
    (h : signedContent ηᵈ ≠ 0) : signedContent η ≠ 0 := by
  intro h'
  apply h
  funext i
  change signedContent ηᵈ i = 0
  rw [dualWeight_signedContent, show signedContent η i.rev = 0 from congrFun h' i.rev, neg_zero]

set_option maxHeartbeats 650000 in
/-- Restrict the original fine character at the central cut and transfer
its bound through the reflected packet and the grading-preserving
change of chamber. The original ordinary quotient is unaffected. -/
theorem centralCut_reflected_half_bound_of_transport
    (h23c : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (Zf : ABPTV.CorrespondingLeviDatum Cf X ωμ α)
    {s j b : ℕ} (hlen : 2 * s + j + b = r)
    (hform : ∀ i, ηᵈ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    {ℓ : ℝ}
    (hlow : ∀ i, |signedContent μ i| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr (Zf.parameter + (Qf).rhoU) i).re| ≤ ℓ) :
    CentralFineRestoredHalfBound ηᵈ hηᵈ hlen hform Yᵈ h23c δᵈ hYᵈ hδᵈ hwtᵈ ℓ := by
  exact reflected_half_bound_of_selected_central_factor μ hμ hf hc Z S h23 h23c
    δa hX hδa hμa Zf hlen hform δ hY L.lowestCentral L.highestCentral hlow

/-- The reflected deformation on the actual central factor of the
original ambient module. The native spectral gap is carried by the
dual equivalence. The half-content estimate is on the fine inducing
module of this same reflected central factor. -/
theorem proposition45_moving_sign_actual_reflected_cut
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (h44 : Lemma44Statement)
    (h23c : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (m + 1)) X) (hH : H.Nondegenerate)
    (Zf : ABPTV.CorrespondingLeviDatum Cf X ωμ α)
    {s j b : ℕ} (hj : 0 < j) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, ηᵈ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hτ : (Dᵣ).IsHighestWeight τ
      (ωᵣ (fun i ↦ (dualWeight (signDetectingWeight s j b) i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hΛ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hΛreal : ∀ i, ((originalNativeFullWeightBasis n).repr Λ i).im = 0)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
    (hgap : ∀ i, |((originalNativeFullWeightBasis n).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis n).repr Λ i).re|)
    (reflectedParameter : Module.Dual ℂ (originalNativeFullCartan r))
    («hλ» : HasInfinitesimalCharacter (Yᵈ).obj.lieAction ((originalLowestPositiveCartan r ηᵈ hηᵈ).centralCharacter reflectedParameter))
    {start : MovingSignInitialQuotient (Yᵈ).obj}
    (hinit : CentralMovingSignInitialDatum ηᵈ hηᵈ hlen hform Yᵈ h23c δᵈ hYᵈ hδᵈ hwtᵈ reflectedParameter h start)
    (hlow : ∀ i, |signedContent μ i| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr (Zf.parameter + (Qf).rhoU) i).re| ≤ ℓ) :
    ∃ hA : SignAmbientOccurrence μ (dualWeight (centralWeight μ)) (signDetectingWeight s j b),
      MovingSignRayFrom start δᵈ (centralDualCompactType τ) ∧ SignAmbientTypeOccurs X μ hA ∧
        IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (m + 1)) D X) := by
  let ψ := zeroFactorFullParameter c
    (@Add.add (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance Zf.parameter (Qf).rhoU)
  have hspec := centralContentSelectedFactor_real_character_gap μ hμ hf hc Z S
    δa hX hδa hμa Zf Λ hΛ hΛreal hgap
  have hDualGap := centralDual_preserves_real_gap η hη Y hY ψ hspec.1 hspec.2.1 hspec.2.2
    reflectedParameter «hλ»
  have hτDual : (Dᵣ).IsHighestWeight (centralDualCompactType τ)
      (ωᵣ (fun i ↦ (signDetectingWeight s j b i : ℂ))) :=
    signDetectingType_highest_after_reflection τ hτ
  have hhalf := centralCut_reflected_half_bound_of_transport μ hμ hf hc δa hX hδa hμa h23 S L
    h23c Zf hlen hform hlow
  have hRay := moving_sign_hc_ray
    (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) ηᵈ hηᵈ hlen hform Yᵈ h23c δᵈ (centralDualCompactType τ)
    hYᵈ hδᵈ hwtᵈ hτDual hj reflectedParameter «hλ» hDualGap.1 hℓ hwidth hDualGap.2 hinit hhalf
  obtain ⟨hA, hI⟩ := proposition45_moving_sign_reflected_transfer μ hμ hc δa hX hδa hμa
    h23 S L h44 H hH hj hlen hform τ hτ hRay
  exact ⟨hA, hRay, hI⟩

end ActualCentralTransfer


end ClassicalFPP.SectionFour
