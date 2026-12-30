import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourContentTransformTwistLowest
import ClassicalFPP.SectionFourGradedShiftComparison
import ClassicalFPP.SectionFourOriginalLocalWeightCoordinates

/-! The exact prescribed compact weight at each transformed content level. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
local notation "c" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "D" => originalNativeCompactWeightData n
local notation "𝔤" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

private def contentTransformRadicalCarrierEquiv :
    (Q).noncompactRadicalSubspace ≃ₗ[ℂ] originalNoncompactGradedRadical n c where
  toFun X := ⟨(X.val : 𝔤), X.val.property, X.property⟩
  invFun X := ⟨⟨X.val, X.property.1⟩, X.property.2⟩
  left_inv X := Subtype.ext (Subtype.ext rfl)
  right_inv X := Subtype.ext rfl
  map_add' X Y := Subtype.ext rfl
  map_smul' z X := Subtype.ext rfl

variable (C : BottomLayerCartan (originalNativeCompactWeightData n)
  (contentTransformParabolic n μ hμ F hmono hodd hs))
local notation "ψ" => originalNativeCompactWeightCoordinates n
local notation "χ" => originalGradedCommonDeterminantCharacter n c
local notation "κ" => parabolicCharacterWeight C (χ)
include C

theorem contentTransform_noncompactShift (T : (D).h) :
    C.noncompactShift T = ∑ i, (symplecticRadicalWeightCoefficient c i : ℂ) *
      originalNativeCompactCartanCoordinates n T i :=
  originalGraded_noncompactShift n (Q) C c
    (contentTransformRadicalCarrierEquiv n μ hμ F hmono hodd hs) (fun _ ↦ rfl) T

theorem contentTransform_noncompactShift_coordinates (i : Fin n) :
    ψ C.noncompactShift i = (symplecticRadicalWeightCoefficient c i : ℂ) := by
  change C.noncompactShift (originalNativeCompactCartanBasis n i) = _
  have he : originalNativeCompactCartanCoordinates n (originalNativeCompactCartanBasis n i) =
      Pi.single i (1 : ℂ) := by
    change originalNativeCompactCartanCoordinates n
      ((originalNativeCompactCartanCoordinates n).symm ((Pi.basisFun ℂ (Fin n)) i)) = _
    rw [(originalNativeCompactCartanCoordinates n).apply_symm_apply]
    ext j
    simp
  exact (contentTransform_noncompactShift n μ hμ F hmono hodd hs C
    (originalNativeCompactCartanBasis n i)).trans (by
      rw [he]
      simp [Pi.single_apply, mul_ite, eq_comm])

theorem contentTransformDeterminantWeight_coordinates (i : Fin n) :
    ψ κ i = ((n + 1 : ℕ) : ℂ) * (gradingSign (c i) : ℂ) :=
  originalGradedCommonDeterminantWeight_coordinates n c C.tangent C.tangent_eq i

/-- The original compact weight, the actual noncompact shift, and the
common determinant differential are all taken on the same Cartan. -/
def contentTransformTwistedWeight (ν : Fin n → ℤ) : C.Weight :=
  let w : C.Weight := originalNativeCompactWeight n (fun i ↦ (ν i : ℂ))
  w - C.noncompactShift + κ

theorem contentTransformTwistedWeight_coordinates (ν : Fin n → ℤ) (i : Fin n) :
    ψ (contentTransformTwistedWeight n μ hμ F hmono hodd hs C ν) i =
      (ν i : ℂ) - (symplecticRadicalWeightCoefficient c i : ℂ) +
        ((n + 1 : ℕ) : ℂ) * (gradingSign (c i) : ℂ) := by
  change ψ (originalNativeCompactWeight n (fun i ↦ (ν i : ℂ))) i -
    ψ C.noncompactShift i + ψ κ i = _
  rw [originalNativeCompactWeight_coordinates,
    contentTransform_noncompactShift_coordinates n μ hμ F hmono hodd hs C i,
    contentTransformDeterminantWeight_coordinates n μ hμ F hmono hodd hs C i]

/-- Every exterior negative level contributes twice to the positive row. -/
theorem contentTransformTwistedWeight_positive
    (a : ℝ) (ha : 0 < a) (ν : Fin n → ℤ) (i : Fin n) (hi : c i = a) :
    ψ (contentTransformTwistedWeight n μ hμ F hmono hodd hs C ν) i =
      (ν i : ℂ) + (contentLevelIndexSet c (-a)).card + 2 * (contentBelowCount c (-a) : ℂ) := by
  rw [contentTransformTwistedWeight_coordinates,
    symplecticRadicalWeightCoefficient_positive_level c a ha i hi, hi, gradingSign_of_pos ha]
  push_cast
  ring

/-- Every exterior positive level contributes twice to the negative folded row. -/
theorem contentTransformTwistedWeight_negative
    (a : ℝ) (ha : 0 < a) (ν : Fin n → ℤ) (i : Fin n) (hi : c i = -a) :
    -(ψ (contentTransformTwistedWeight n μ hμ F hmono hodd hs C ν) i) =
      -(ν i : ℂ) + (contentLevelIndexSet c a).card + 2 * (contentAboveCount c a : ℂ) := by
  rw [contentTransformTwistedWeight_coordinates,
    symplecticRadicalWeightCoefficient_negative_level c a ha i hi, hi,
    gradingSign_of_neg (neg_neg_of_pos ha)]
  push_cast
  ring

/-- The chosen positive row has its exact local folded coordinate;
no ternary-grading or exterior-level assumption is imposed. -/
theorem contentTransformTwistedWeight_top_coordinate
    (a : ℝ) (ha : 0 < a) (ν : Fin n → ℤ)
    (i : Fin (contentLevelIndexSet c a).card) :
    ψ (contentTransformTwistedWeight n μ hμ F hmono hodd hs C ν) (contentLevelIndex c a i) =
      ((contentLocalTwistedWeight c a ν).top i : ℂ) := by
  rw [contentTransformTwistedWeight_coordinates, contentLevelIndex_level c a i,
    gradingSign_of_pos ha]
  simp only [contentLocalTwistedWeight, Int.cast_one, mul_one]
  push_cast
  ring

/-- The decreasing negative row carries the contragredient sign. -/
theorem contentTransformTwistedWeight_bottom_coordinate
    (a : ℝ) (ha : 0 < a) (ν : Fin n → ℤ)
    (i : Fin (contentLevelIndexSet c (-a)).card) :
    ψ (contentTransformTwistedWeight n μ hμ F hmono hodd hs C ν)
        (contentNegativeLevelIndex c a i) =
      -((contentLocalTwistedWeight c a ν).bottom i : ℂ) := by
  rw [contentTransformTwistedWeight_coordinates, contentNegativeLevelIndex_level c a i,
    gradingSign_of_neg (neg_neg_of_pos ha)]
  simp only [contentLocalTwistedWeight, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
  push_cast
  ring

theorem contentTransformTwistedWeight_complement_coordinates
    (a : ℝ) (ha : 0 < a) (ν ρ : Fin n → ℤ)
    (hout : ∀ i, |c i| ≠ a → ν i = ρ i)
    (i : Fin (contentLocalComplementSet c a).card) :
    ψ (contentTransformTwistedWeight n μ hμ F hmono hodd hs C ν)
        ((contentLocalProductAxes c a ha).symm (.inr i)) =
      ψ (contentTransformTwistedWeight n μ hμ F hmono hodd hs C ρ)
        ((contentLocalProductAxes c a ha).symm (.inr i)) := by
  rw [contentTransformTwistedWeight_coordinates, contentTransformTwistedWeight_coordinates,
    hout _ (contentLocalProductAxes_complement c a ha i)]

/-- The supplied selected Levi weight gives this same twisted weight
for every ambient integral variation. -/
theorem contentTransformTwistedWeight_selected

    {X : HC.{0} (splitSymplecticPresentation n).pair} {lambdaA : C.Weight}
    (Z : ABPTV.CorrespondingLeviDatum C X
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) lambdaA)
    (ν : Fin n → ℤ) :
    let wν : C.Weight := originalNativeCompactWeight n (fun i ↦ (ν i : ℂ))
    let wμ : C.Weight := originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
    contentTransformTwistedWeight n μ hμ F hmono hodd hs C ν =
      (Z.lowestWeight + (wν - wμ)) + κ := by
  intro wν wμ
  have hz : Z.lowestWeight = wμ - C.noncompactShift :=
    eq_sub_iff_add_eq.mpr Z.weight_shift.symm
  change wν - C.noncompactShift + κ = _
  rw [hz]
  abel

end ClassicalFPP.SectionFour
