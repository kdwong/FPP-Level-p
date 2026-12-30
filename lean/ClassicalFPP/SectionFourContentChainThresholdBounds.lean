import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourContentStagesSelectedCharacter
import ClassicalFPP.SectionFourSelectedFactorCharacterSpectrum
import ClassicalFPP.SectionFourChainCoordinateBounds
import ClassicalFPP.SectionFourContentChainAxisBounds
import ClassicalFPP.SectionFourContentChainBound
import ClassicalFPP.SectionFourContentChainSpectralSeparation

/-! Threshold inequalities for one common selected fine-Levi parameter. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private abbrev chainAmbientParameter (m : ℕ) := Module.Dual ℂ (originalNativeFullCartan m)

attribute [local instance] LieRing.ofAssociativeRing
private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "P" => originalSymplecticCartanPair (n + 1)
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "Qfine" => originalContentParabolic (n + 1) μ hμ hc
local notation "Cfine" => originalContentBottomLayerCartan (n + 1) μ hμ hc
local notation "Wgt" => Module.Dual ℂ (Qfine).C.h
local notation "F" => contentChainGrading (signedContent μ)
local notation "hm" => contentChainGrading_monotone (signedContent μ)
local notation "ho" => contentChainGrading_odd (signedContent μ)
local notation "hs" => contentChainTransform_ne_zero (signedContent μ) hc
local notation "c" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic (n + 1) μ hμ (F) (hm) (ho) (hs)
local notation "C" => contentTransformBottomLayerCartan (n + 1) μ hμ (F) (hm) (ho) (hs)
local notation "ωμ" => originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))
local notation "α" => originalNativeCompactWeight (n + 1) (fun i ↦ (signedContent μ i : ℂ))
local notation "b" => originalNativeFullWeightBasis (n + 1)

variable (X : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
  (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
  (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).IsIrreducible)
  (hlow : (originalNativeCompactWeightData (n + 1)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction δ)
  (hweight : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
    (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))
  (Zfine : ABPTV.CorrespondingLeviDatum (originalContentBottomLayerCartan (n + 1) μ hμ hc) X
    (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))
    (originalNativeCompactWeight (n + 1) (fun i ↦ (signedContent μ i : ℂ))))
  (I : ABPTV.BottomLayerInput
    (contentTransformBottomLayerCartan (n + 1) μ hμ
      (contentChainGrading (signedContent μ)) (contentChainGrading_monotone (signedContent μ))
      (contentChainGrading_odd (signedContent μ)) (contentChainTransform_ne_zero (signedContent μ) hc)) X)
  (hI : I.weight = originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))
  (hIA : I.lambdaA = originalNativeCompactWeight (n + 1) (fun i ↦ (signedContent μ i : ℂ)))
  (Iraw : ABPTV.BottomLayerInput
    (contentTransformBottomLayerCartan (n + 1) μ hμ id monotone_id (fun _ ↦ rfl) hc) X)
  (hIraw : Iraw.weight = originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))

local notation "Z" => I.selectedLevi h23
local notation "Ψ" => @Add.add (Wgt) inferInstance Zfine.parameter (Qfine).rhoU

include n μ hμ hc X δ hX hlow hweight h23 Zfine I hI hIA in
/-- Every actual selected chain module is assigned the same full fine
ambient parameter, with its own nilradical half-sum subtracted. -/
theorem contentChain_selected_common_character :
    (Q).HasLeviInfinitesimalCharacter
      (Z).inducing (@Sub.sub (Wgt) inferInstance (Ψ) (Q).rhoU) := by
  have hcommon {ξ β : (C).Weight} (hξ : ξ = (ωμ)) (hβ : β = (α))
      (Z₂ : ABPTV.CorrespondingLeviDatum (C) X ξ β) :
      (Q).HasLeviInfinitesimalCharacter Z₂.inducing (@Sub.sub (Wgt) inferInstance (Ψ) (Q).rhoU) := by
    subst ξ β
    exact contentTransform_selected_character_common_ambient (n + 1) μ hμ hc (F) (hm) (ho) (hs)
      δ hX hlow hweight Zfine Z₂
  exact hcommon hI hIA (Z)

variable (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
  (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X, v ≠ 0 → 0 < (H.toForm v v).re)
  (Λ : chainAmbientParameter (n + 1))
  (hχ : HasInfinitesimalCharacter X.obj.lieAction
    ((contentTransformParabolic (n + 1) μ hμ
      (contentChainGrading (signedContent μ)) (contentChainGrading_monotone (signedContent μ))
      (contentChainGrading_odd (signedContent μ))
      (contentChainTransform_ne_zero (signedContent μ) hc)).C.centralCharacter Λ))
  (hΛ : ∀ i : Fin (n + 1), ((originalNativeFullWeightBasis (n + 1)).repr Λ i).im = 0)
  (hrealRaw : ∀ (t : ℝ) (ht : 0 < t), (∃ i : Fin (n + 1), |signedContent μ i| = t) →
    ∀ S₀ : ContentTransformSelectedLeviFactors (n + 1) μ hμ id monotone_id (fun _ ↦ rfl) hc
      (contentTransformBottomLayerCartan (n + 1) μ hμ id monotone_id (fun _ ↦ rfl) hc)
      X (Iraw) h23 t ht,
      Nonempty (ContentLevelUnitaryRealization (signedContent μ) t ht μ S₀.Y))

include n μ hμ hc X δ hX hlow hweight h23 Zfine I hI hIA Iraw hIraw H hH hpos Λ hχ hΛ hrealRaw in
/-- Every original axis on one actual chain satisfies its threshold
inequality in the single full ambient parameter of the selected fine module. -/
theorem contentChain_selected_factor_threshold
    (a : ℝ) (ha : 0 < a)
    (S : ContentTransformSelectedLeviFactors (n + 1) μ hμ (F) (hm) (ho) (hs) (C) X (I) h23 a ha)
    (R : ContentLevelUnitaryRealization c a ha μ S.Y)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hgap : ∀ i, |((b).repr Λ i).re| ≤ ℓ ∨ h ≤ |((b).repr Λ i).re|) :
    ∀ i, |c i| = a →
      (h ≤ |signedContent μ i| →
        h ≤ (gradingSign (signedContent μ i) : ℝ) * (((b).repr (Ψ) i).re)) ∧
      (|signedContent μ i| < h → |((b).repr (Ψ) i).re| ≤ ℓ) := by
  intro i hi
  have hsep : (∀ x ∈ R.datum.spectrum, h ≤ x - contentLevelDelta c a) ∨
      ∀ x ∈ R.datum.spectrum, |x - contentLevelDelta c a| ≤ ℓ := by
    by_cases hanchor : ∃ k : Fin (n + 1), |c k| = a ∧ |signedContent μ k| ≤ 1
    · exact Or.inr (contentChain_absolute_spectrum_bound μ hμ hc X (I) h23 a ha
        (Iraw) H hH hpos hI hIraw Λ hχ hΛ hrealRaw S R hℓ hwidth hgap hanchor)
    · exact contentChain_signed_spectral_separation μ hμ hc X (I) h23 a ha H hH hpos hI
        Λ hχ hΛ S R.unitary R.conjugation_eq R.standard R.theorem31.2.2.2
        R.theorem31.1 R.datum R.valid R.local_weight R.iso hℓ hwidth hgap ⟨i, hi⟩
        (fun k hk ↦ lt_of_not_ge (fun hn ↦ hanchor ⟨k, hk, hn⟩))
  let lam : Module.Dual ℂ (Q).C.h := @Sub.sub (Wgt) inferInstance (Ψ) (Q).rhoU
  have hZ : (Q).HasLeviInfinitesimalCharacter (Z).inducing lam :=
    contentChain_selected_common_character μ hμ hc X δ hX hlow hweight h23 Zfine I hI hIA
  obtain ⟨row, hrow, π, hπ⟩ := contentTransformSelectedFactor_signed_ambient_spectrum_at
    (n + 1) μ hμ (F) (hm) (ho) (hs) a ha X (I) h23 lam hZ S
      R.unitary R.conjugation_eq R.standard.2.2 R.datum R.valid R.iso
  let order := contentLocalNativeHeightOrder c a ha μ hμ
  let axes := contentLocalProductAxes c a ha
  let p := (contentLevelIndexSet c a).card
  let q := (contentLevelIndexSet c (-a)).card
  let param : Fin (n + 1) → ℂ := (b).repr (Ψ)
  have hcancel : @Add.add (Wgt) inferInstance lam (Q).rhoU = (Ψ) := sub_add_cancel _ _
  have hparam (j : Fin (p + q)) :
      (compactFactorSigns p q ((π.trans order) j) : ℂ) *
        param (axes.symm (.inl ((π.trans order) j))) =
          ((row j - contentLevelDelta c a : ℝ) : ℂ) := by
    change (compactFactorSigns p q (order (π j)) : ℂ) *
      (b).repr (Ψ) (axes.symm (.inl (order (π j)))) = _
    have hcoord := congrArg
      (fun w : Wgt ↦ (b).repr w (axes.symm (.inl (order (π j))))) hcancel
    exact (congrArg (fun z : ℂ ↦ (compactFactorSigns p q (order (π j)) : ℂ) * z)
      hcoord.symm).trans (hπ j)
  exact contentChain_signed_row_threshold_on_fibre μ hμ a ha R.datum R.valid R.local_weight
    row hrow (π.trans order) param hparam (by linarith) hsep i hi

include n μ hμ hc X δ hX hlow hweight h23 Zfine I hI hIA Iraw hIraw H hH hpos Λ hχ hΛ hrealRaw in
/-- All nonzero fine-content axes satisfy the threshold inequalities
for one common fine-Levi parameter. Only genuine unitary realizations
of the actual raw and chain factors are supplied. -/
theorem contentChain_nonzero_threshold_bounds
    (hrealChain : ∀ (a : ℝ) (ha : 0 < a), (∃ i : Fin (n + 1), |c i| = a) →
      ∀ S : ContentTransformSelectedLeviFactors (n + 1) μ hμ (F) (hm) (ho) (hs) (C) X (I) h23 a ha,
        Nonempty (ContentLevelUnitaryRealization c a ha μ S.Y))
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hgap : ∀ i, |((b).repr Λ i).re| ≤ ℓ ∨ h ≤ |((b).repr Λ i).re|) :
    ∀ i, signedContent μ i ≠ 0 →
      (h ≤ |signedContent μ i| →
        h ≤ (gradingSign (signedContent μ i) : ℝ) * (((b).repr (Ψ) i).re)) ∧
      (|signedContent μ i| < h → |((b).repr (Ψ) i).re| ≤ ℓ) := by
  intro i hi
  let a := |c i|
  have ha : 0 < a := abs_pos.mpr ((contentChainGrading_ne_zero_iff (signedContent μ) i).mpr hi)
  obtain ⟨S⟩ := contentTransformSelectedLevi_factors_exist (n + 1) μ hμ (F) (hm) (ho) (hs)
    (C) X (I) h23 a ha H hH
  obtain ⟨R⟩ := hrealChain a ha ⟨i, rfl⟩ S
  exact contentChain_selected_factor_threshold μ hμ hc X δ hX hlow hweight h23 Zfine I hI hIA Iraw hIraw
    H hH hpos Λ hχ hΛ hrealRaw a ha S R hℓ hwidth hgap i rfl

include n μ hμ hc X δ hX hlow hweight h23 Zfine I hI hIA Iraw hIraw H hH hpos Λ hχ hΛ hrealRaw in
/-- The half-content portion of the ambient fine character satisfies the
low bound, with the same normalized parameter as in induction in stages. -/
theorem contentChain_half_content_bound
    (hrealChain : ∀ (a : ℝ) (ha : 0 < a), (∃ i : Fin (n + 1), |c i| = a) →
      ∀ S : ContentTransformSelectedLeviFactors (n + 1) μ hμ (F) (hm) (ho) (hs) (C) X (I) h23 a ha,
        Nonempty (ContentLevelUnitaryRealization c a ha μ S.Y))
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hgap : ∀ i, |((b).repr Λ i).re| ≤ ℓ ∨ h ≤ |((b).repr Λ i).re|) :
    ∀ i, |signedContent μ i| = 1 / 2 → |((b).repr (Ψ) i).re| ≤ ℓ := by
  have hbounds := contentChain_nonzero_threshold_bounds μ hμ hc X δ hX hlow hweight h23
    Zfine I hI hIA Iraw hIraw H hH hpos Λ hχ hΛ hrealRaw hrealChain hℓ hwidth hgap
  intro i hi
  have hne : signedContent μ i ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hi
    norm_num at hi
  exact (hbounds i hne).2 (by rw [hi]; linarith)

end ClassicalFPP.SectionFour
