import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourContentSegmentCoordinates

/-! The actual selected datum and classical coordinates of a threshold segment. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

theorem thresholdContentValue_values (a x : ℝ) :
    thresholdContentValue a x = -1 ∨ thresholdContentValue a x = 0 ∨
      thresholdContentValue a x = 1 := by
  unfold thresholdContentValue
  split_ifs <;> norm_num

/-- A coordinate is retained precisely when its absolute value reaches the threshold. -/
theorem thresholdContentValue_ne_zero_iff (a x : ℝ) :
    thresholdContentValue a x ≠ 0 ↔ a ≤ |x| := by
  unfold thresholdContentValue
  split_ifs with hp hn
  · exact iff_of_true one_ne_zero (hp.trans (le_abs_self x))
  · exact iff_of_true (neg_ne_zero.mpr one_ne_zero)
      ((show a ≤ -x by linarith).trans (neg_le_abs x))
  · exact iff_of_false (fun hz ↦ hz rfl)
      (not_le.mpr (abs_lt.mpr ⟨lt_of_not_ge hn, lt_of_not_ge hp⟩))

/-- A nonempty absolute-content threshold gives a nonzero actual grading. -/
theorem thresholdContentGrading_ne_zero {I : Type*} (c : I → ℝ) (a : ℝ)
    (hhigh : ∃ i, a ≤ |c i|) : thresholdContentValue a ∘ c ≠ 0 := by
  obtain ⟨i, hi⟩ := hhigh
  intro hz
  exact (thresholdContentValue_ne_zero_iff a (c i)).mpr hi (congrFun hz i)

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "ω" => originalNativeCompactWeight n

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (a : ℝ) (ha : 0 < a)
  (hhigh : ∃ i, a ≤ |signedContent μ i|)
local notation "F" => thresholdContentValue a
local notation "hmono" => thresholdContentValue_monotone ha
local notation "hodd" => thresholdContentValue_odd ha
local notation "hs" => thresholdContentGrading_ne_zero (signedContent μ) a hhigh

/-- The proper original parabolic retaining the indicated high contents. -/
def thresholdContentParabolic := contentTransformParabolic n μ hμ (F) (hmono) (hodd) (hs)

/-- The fixed original Cartan and form for this actual threshold parabolic. -/
def thresholdContentBottomLayerCartan : BottomLayerCartan (D)
    (thresholdContentParabolic n μ hμ a ha hhigh) :=
  contentTransformBottomLayerCartan n μ hμ (F) (hmono) (hodd) (hs)

local notation "Q" => thresholdContentParabolic n μ hμ a ha hhigh
local notation "C" => thresholdContentBottomLayerCartan n μ hμ a ha hhigh

/-- Its actual standard classical root frame is constructed, not assumed. -/
def thresholdContentSegmentCoordinates (param : Module.Dual ℂ (Q).C.h) :
    SectionThree.ClassicalSegmentCoordinates (Q) param (Fin n) :=
  contentTransformSegmentCoordinates n μ hμ (F) (hmono) (hodd) (hs)
    (fun i ↦ thresholdContentValue_values a (signedContent μ i)) param

theorem thresholdContentSegment_nonempty (param : Module.Dual ℂ (Q).C.h) :
    (thresholdContentSegmentCoordinates n μ hμ a ha hhigh param).segment.Nonempty := by
  obtain ⟨i, hi⟩ := hhigh
  exact ⟨i, (thresholdContentValue_ne_zero_iff a (signedContent μ i)).mpr hi⟩

/-- The actual prescribed original lowest type supplies the input of 2.3. -/
def thresholdContentBottomLayerInput
    (X : HC.{0} (splitSymplecticPresentation n).pair) (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (hlow : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hδ : (D).IsHighestWeight δ (ω (fun i ↦ (μ i : ℂ)))) : ABPTV.BottomLayerInput (C) X :=
  contentTransformBottomLayerInput n μ hμ (F) (hmono) (hodd) (hs) X δ hX hlow hδ

/-- The selected representation is the genuine one supplied by 2.3
for the constructed proper threshold parabolic of the same original X. -/
def thresholdContentSelectedDatum
    (X : HC.{0} (splitSymplecticPresentation n).pair) (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (hlow : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hδ : (D).IsHighestWeight δ (ω (fun i ↦ (μ i : ℂ))))
    (h23 : ABPTV.Theorem23Statement (P)) : ABPTV.SelectedCohomologicalDatum (Q) X :=
  ((thresholdContentBottomLayerInput n μ hμ a ha hhigh X δ hX hlow hδ).selectedLevi h23).toSelectedCohomologicalDatum

end ClassicalFPP.SectionFour
