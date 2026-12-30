import AlgebraicFPP.Symplectic.CanonicalRange
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SectionFourContentThresholdSupport
import ClassicalFPP.SectionFourContentStagesSelectedCharacter

/-! The proper good-range realization forced by low zero-factor coordinates. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "c" => signedContent μ
local notation "Qfine" => originalContentParabolic n μ hμ hc
local notation "Cfine" => originalContentBottomLayerCartan n μ hμ hc
local notation "Wgt" => Module.Dual ℂ (originalNativeFullCartan n)
local notation "b" => originalNativeFullWeightBasis n
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))

variable (X : HC.{0} (splitSymplecticPresentation n).pair) (δ : CompactType (compactSymplecticCoordinateAlgebra n))
  (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
  (hweight : (originalNativeCompactWeightData n).IsHighestWeight δ
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
  (hIrred : ABPTV.GoodRangeSimple («P» := originalSymplecticCartanPair n)
      (originalCompact_isLinearlyReductive n))
  (Zfine : ABPTV.CorrespondingLeviDatum (originalContentBottomLayerCartan n μ hμ hc) X
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
    (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))))
local notation "Ψ" => @Add.add (Wgt) inferInstance Zfine.parameter (Qfine).rhoU

include n μ hμ hc X δ hX hlow hweight h23 hIrred Zfine

/-- If all zero-content coordinates of the common selected parameter are
low, the actual threshold selected datum lies in good range. The retained
segment, its nonemptiness, its character, and both coordinate inequalities
are derived from the original coordinate bounds. -/
theorem threshold_proper_weaklyGood_realization_of_zero_low
    {ℓ h : ℝ} (hh : 0 < h) (hlh : ℓ < h)
    (hnonzero : ∀ i : Fin n, c i ≠ 0 →
      (h ≤ |c i| → h ≤ (if c i < 0 then -((b).repr (Ψ) i).re else ((b).repr (Ψ) i).re)) ∧
      (|c i| < h → |((b).repr (Ψ) i).re| ≤ ℓ))
    (hzero : ∀ i : Fin n, c i = 0 → |((b).repr (Ψ) i).re| ≤ ℓ)
    (hhighocc : ∃ i : Fin n, h ≤ |((b).repr (Ψ) i).re|) :
    ABPTV.HasProperWeaklyGood («P» := originalSymplecticCartanPair n)
      (originalCompact_isLinearlyReductive n) X := by
  have hhigh : ∃ i : Fin n, h ≤ |c i| := by
    obtain ⟨i, hi⟩ := hhighocc
    refine ⟨i, le_of_not_gt ?_⟩
    intro hn
    have hlowi : |((b).repr (Ψ) i).re| ≤ ℓ := by
      by_cases hz : c i = 0
      · exact hzero i hz
      · exact (hnonzero i hz).2 hn
    exact (not_le_of_gt hlh) (hi.trans hlowi)
  let hs := thresholdContentGrading_ne_zero c h hhigh
  let Q := thresholdContentParabolic n μ hμ h hh hhigh
  let C : BottomLayerCartan (originalNativeCompactWeightData n) Q :=
    thresholdContentBottomLayerCartan n μ hμ h hh hhigh
  let I : ABPTV.BottomLayerInput C X :=
    thresholdContentBottomLayerInput n μ hμ h hh hhigh X δ hX hlow hweight
  let Z : ABPTV.CorrespondingLeviDatum C X (ωμ) (α) := I.selectedLevi h23
  let originalSelected : ABPTV.SelectedCohomologicalDatum Q X := Z.toSelectedCohomologicalDatum
  let param : Wgt := @Sub.sub (Wgt) inferInstance (Ψ) Q.rhoU
  have hchar : Q.HasLeviInfinitesimalCharacter originalSelected.inducing param :=
    contentTransform_selected_character_common_ambient n μ hμ hc
      (thresholdContentValue h) (thresholdContentValue_monotone hh) (thresholdContentValue_odd hh) hs
      δ hX hlow hweight Zfine Z
  let S : ABPTV.SelectedCohomologicalDatum Q X :=
    { originalSelected with parameter := param, character := hchar }
  let frame := thresholdContentSegmentCoordinates n μ hμ h hh hhigh param
  have hparam : S.parameter + Q.rhoU = (Ψ) := sub_add_cancel _ _
  have hcoord (i : Fin n) :
      (frame.basis.repr (S.parameter + Q.rhoU) i).re =
        if thresholdContentValue h (c i) < 0 then -((b).repr (Ψ) i).re else ((b).repr (Ψ) i).re := by
    rw [hparam]
    have he := contentTransformSegmentCoordinates_repr n μ hμ (thresholdContentValue h)
      (thresholdContentValue_monotone hh) (thresholdContentValue_odd hh) hs
      (fun i ↦ thresholdContentValue_values h (c i)) param (Ψ) i
    convert congrArg Complex.re he using 1 <;>
      simp only [frame, thresholdContentSegmentCoordinates, contentTransformWeightBasis,
        Function.comp_apply, apply_ite Complex.re, Complex.neg_re] <;> rfl
  have hretained : ∀ i ∈ frame.segment,
      h ≤ (frame.basis.repr (S.parameter + Q.rhoU) i).re := by
    intro i hi
    change thresholdContentValue h (c i) ≠ 0 at hi
    have hci : c i ≠ 0 := by
      intro hz
      exact hi (by rw [hz, thresholdContentValue_zero hh])
    have hb := (hnonzero i hci).1 ((thresholdContentValue_nonzero_iff hh).mp hi)
    simpa only [hcoord, thresholdContentValue_negative_of_nonzero hh hi] using hb
  have hremaining : ∀ i ∉ frame.segment,
      |(frame.basis.repr (S.parameter + Q.rhoU) i).re| ≤ ℓ := by
    intro i hi
    change ¬ thresholdContentValue h (c i) ≠ 0 at hi
    rw [hcoord, not_ne_iff.mp hi, if_neg (lt_irrefl (0 : ℝ))]
    by_cases hz : c i = 0
    · exact hzero i hz
    · exact (hnonzero i hz).2
        (lt_of_not_ge (fun hn ↦ hi ((thresholdContentValue_nonzero_iff hh).mpr hn)))
  exact ABPTV.realization_of_separated_induction («P» := originalSymplecticCartanPair n)
    (originalCompact_isLinearlyReductive n) S frame hX hIrred hh hlh hretained hremaining

end ClassicalFPP.SectionFour
