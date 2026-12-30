import ClassicalFPP.SectionFourCoarseFoldedWeight
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralContents
import ClassicalFPP.SectionFourContentTransformSelectedWeights
import ClassicalFPP.SectionFourContentTransformInput
import ClassicalFPP.SectionFourZeroPrescribedWeight

/-! The original selected inducing weight at the central content cut. -/

noncomputable section
open Langlands.HarishChandra
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

/-- The central grading kills precisely the contents of absolute value
at most one half. It leaves all the exterior fibres unchanged. -/
def centralContentValue (x : ℝ) : ℝ :=
  if 1 / 2 < x then x else if x < -1 / 2 then x else 0

theorem centralContentValue_monotone : Monotone centralContentValue := by
  intro x y hxy
  unfold centralContentValue
  split_ifs <;> linarith

theorem centralContentValue_odd (x : ℝ) : centralContentValue (-x) = -centralContentValue x := by
  unfold centralContentValue
  split_ifs <;> norm_num <;> linarith

theorem centralContentValue_eq_zero (x : ℝ) : centralContentValue x = 0 ↔ |x| ≤ 1 / 2 := by
  rw [abs_le]
  unfold centralContentValue
  split_ifs <;> constructor
  all_goals first | exact fun _ ↦ rfl | (intro h; constructor <;> linarith) | (intro h; linarith)

theorem centralContentValue_fixed (x : ℝ) (hx : centralContentValue x ≠ 0) :
    centralContentValue x = x := by
  unfold centralContentValue at *
  split_ifs at * <;> first | rfl | contradiction

theorem centralContentValue_exterior (x : ℝ) (hx : centralContentValue x ≠ 0) :
    1 / 2 < |centralContentValue x| := by
  rw [centralContentValue_fixed x hx]
  exact lt_of_not_ge (fun h ↦ hx ((centralContentValue_eq_zero x).mpr h))

theorem centralContentValue_positive_count {n : ℕ} (μ : Fin n → ℤ) :
    contentAboveCount (centralContentValue ∘ signedContent μ) 0 = (positiveIndices μ).card := by
  unfold contentAboveCount
  apply congrArg Finset.card
  ext i
  simp only [positiveIndices, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
    centralContentValue]
  split_ifs <;> constructor <;> intro h <;> linarith

theorem centralContentValue_negative_count {n : ℕ} (μ : Fin n → ℤ) :
    contentBelowCount (centralContentValue ∘ signedContent μ) 0 = (negativeIndices μ).card := by
  unfold contentBelowCount
  apply congrArg Finset.card
  ext i
  simp only [negativeIndices, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
    centralContentValue]
  split_ifs <;> constructor <;> intro h <;> linarith

theorem centralContentValue_radical {n : ℕ} (μ : Fin n → ℤ) (i : Fin n)
    (hi : centralContentValue (signedContent μ i) = 0) :
    symplecticRadicalWeightCoefficient (centralContentValue ∘ signedContent μ) i =
      ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card := by
  rw [symplecticRadicalWeightCoefficient_zero (centralContentValue ∘ signedContent μ) i hi, gradingSign_sum_counts,
    centralContentValue_positive_count, centralContentValue_negative_count]

theorem centralContentValue_centralIndex {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i : Fin (centralRank μ)) : centralContentValue (signedContent μ (centralIndex μ i)) = 0 := by
  have h := (Finset.mem_filter.mp (centralIndex_mem μ hμ i)).2
  rw [abs_le] at h
  rw [centralContentValue, if_neg (by linarith), if_neg (by linarith)]

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hs : centralContentValue ∘ signedContent μ ≠ 0)

/-- The actual proper original parabolic retaining the compact interval
whose signed contents have absolute value at most one half. -/
def centralContentParabolic := contentTransformParabolic n μ hμ centralContentValue
  centralContentValue_monotone centralContentValue_odd hs

def centralContentBottomLayerCartan : BottomLayerCartan (originalNativeCompactWeightData n)
    (centralContentParabolic n μ hμ hs) :=
  contentTransformBottomLayerCartan n μ hμ centralContentValue
    centralContentValue_monotone centralContentValue_odd hs

/-- On every retained original coordinate, the actual inducing compact
weight is μ_i-(P-Q). The common determinant twist is trivial there. -/
theorem centralContentTwistedWeight_coordinates
    (C : BottomLayerCartan (originalNativeCompactWeightData n) (centralContentParabolic n μ hμ hs))
    (i : Fin (centralRank μ)) :
    originalNativeCompactWeightCoordinates n
      (contentTransformTwistedWeight n μ hμ centralContentValue centralContentValue_monotone
        centralContentValue_odd hs C μ) (centralIndex μ i) = (centralWeight μ i : ℂ) := by
  have hi := centralContentValue_centralIndex μ hμ i
  have hrad := centralContentValue_radical μ (centralIndex μ i) hi
  rw [contentTransformTwistedWeight_coordinates, hrad]
  change (μ (centralIndex μ i) : ℂ) -
    (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card : ℤ) +
      ((n + 1 : ℕ) : ℂ) * (gradingSign (centralContentValue (signedContent μ (centralIndex μ i))) : ℂ) = _
  rw [hi]
  simp only [gradingSign, lt_self_iff_false, if_false, Int.cast_zero, mul_zero, add_zero,
    centralWeight, Int.cast_sub, Int.cast_natCast]

/-- The original lowest type supplies the actual selected Levi datum
for the central content parabolic. -/
def centralContentBottomLayerInput
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hδ : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))) :
    ABPTV.BottomLayerInput (centralContentBottomLayerCartan n μ hμ hs) X :=
  contentTransformBottomLayerInput n μ hμ centralContentValue centralContentValue_monotone
    centralContentValue_odd hs X δ hX hlow hδ

/-- The central weight is the literal restriction of the lowest weight
of the actual selected inducing representation supplied by Theorem 2.3. -/
theorem centralSelectedLevi_lowestWeight_coordinates

    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hδ : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
    (i : Fin (centralRank μ)) :
    originalNativeCompactWeightCoordinates n
      ((centralContentBottomLayerInput n μ hμ hs X δ hX hlow hδ).selectedLevi h23).lowestWeight
        (centralIndex μ i) = (centralWeight μ i : ℂ) := by
  let C := centralContentBottomLayerCartan n μ hμ hs
  let I := centralContentBottomLayerInput n μ hμ hs X δ hX hlow hδ
  let Z := I.selectedLevi h23
  have hshift : originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)) =
      Z.lowestWeight + C.noncompactShift := Z.weight_shift
  have hw := congrArg (fun ξ ↦ originalNativeCompactWeightCoordinates n ξ (centralIndex μ i)) hshift
  rw [map_add, Pi.add_apply, originalNativeCompactWeight_coordinates] at hw
  have hr := contentTransform_noncompactShift_coordinates n μ hμ centralContentValue
    centralContentValue_monotone centralContentValue_odd hs C (centralIndex μ i)
  have hi := centralContentValue_centralIndex μ hμ i
  have hrad := centralContentValue_radical μ (centralIndex μ i) hi
  rw [hr, hrad] at hw
  change originalNativeCompactWeightCoordinates n Z.lowestWeight (centralIndex μ i) = _
  rw [centralWeight, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  push_cast at hw
  exact eq_sub_of_add_eq hw.symm

end ClassicalFPP.SectionFour
