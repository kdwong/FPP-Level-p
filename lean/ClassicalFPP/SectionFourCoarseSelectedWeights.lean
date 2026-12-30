import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCoarseContentParabolic
import ClassicalFPP.SectionFourGradedShiftComparison
import ClassicalFPP.SectionFourGradedDeterminantWeight
import ClassicalFPP.SectionFourCoarseFoldedWeight
import ClassicalFPP.SectionFourParabolicCharacterHighest
import ClassicalFPP.SectionFourContentLevelProductAxes

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

/-- The integral determinant power on the full merged nonzero-content factor. -/
def coarseDeterminantCharacter (n : ℕ) (c : Fin n → ℝ) :
    PairCharacter (originalGradedLeviPair n (signContentGrading c)) :=
  originalContentLeviDeterminantCharacter n (signContentGrading c) 1

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
include hμ hc
local notation "s" => signContentGrading (signedContent μ)
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "Q" => coarseContentParabolic n μ hμ hc
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "χ" => coarseDeterminantCharacter n (signedContent μ)

private def coarseRadicalCarrierEquiv :
    (Q).noncompactRadicalSubspace ≃ₗ[ℂ] originalNoncompactGradedRadical n s where
  toFun X := ⟨(X.val : g), X.val.property, X.property⟩
  invFun X := ⟨⟨X.val, X.property.1⟩, X.property.2⟩
  left_inv X := Subtype.ext (Subtype.ext rfl)
  right_inv X := Subtype.ext rfl
  map_add' X Y := Subtype.ext rfl
  map_smul' z X := Subtype.ext rfl

/-- The original real form makes the integral merged determinant character unitary. -/
theorem coarseDeterminant_unitary (hreal : (P).AdjointDefinedOverReal) :
    (χ).IsUnitary ((Q).leviPairConjugation hreal) := by
  have hcoordinate (x : ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n s) :
      ((Q).compactLeviCoordinateConjugation hreal).equiv x =
        (CoordinateConjugation.complexification (compactLeviCoordinateAlgebra n s)).equiv x := by
    obtain ⟨y, rfl⟩ := (Q).restriction_surjective x
    rw [(Q).compactLeviCoordinateConjugation_apply hreal]
    exact compactLeviComplexRestriction_conjugation n s y
  apply originalContentLeviDeterminant_unitary n s 1 zero_lt_one
  · intro Y
    apply Subtype.ext
    rfl
  · exact hcoordinate

set_option backward.isDefEq.respectTransparency.types true
variable (C : BottomLayerCartan (originalNativeCompactWeightData n)
  (coarseContentParabolic n μ hμ hc))
include C
local notation "ψ" => originalNativeCompactWeightCoordinates n
local notation "κ" => parabolicCharacterWeight C (χ)

/-- The noncompact shift of the actual coarser parabolic. -/
theorem coarseContent_noncompactShift (T : (D).h) :
    C.noncompactShift T = ∑ i, (symplecticRadicalWeightCoefficient s i : ℂ) *
      originalNativeCompactCartanCoordinates n T i :=
  originalGraded_noncompactShift n (Q) C s (coarseRadicalCarrierEquiv n μ hμ hc)
    (fun _ ↦ rfl) T

theorem coarseContent_noncompactShift_coordinates (i : Fin n) :
    ψ C.noncompactShift i = (symplecticRadicalWeightCoefficient s i : ℂ) := by
  have hcoord : originalNativeCompactCartanCoordinates n (originalNativeCompactCartanBasis n i) =
      Pi.single i (1 : ℂ) := by
    change originalNativeCompactCartanCoordinates n
      ((originalNativeCompactCartanCoordinates n).symm ((Pi.basisFun ℂ (Fin n)) i)) = _
    rw [(originalNativeCompactCartanCoordinates n).apply_symm_apply]
    ext j
    simp
  change C.noncompactShift (originalNativeCompactCartanBasis n i) = _
  rw [coarseContent_noncompactShift n μ hμ hc C _, hcoord]
  simp [Pi.single_apply, mul_ite, eq_comm]

theorem coarseDeterminantWeight_coordinates (i : Fin n) :
    ψ κ i = ((n + 1 : ℕ) : ℂ) * (gradingSign (s i) : ℂ) := by
  change ψ (originalGradedDeterminantWeight n s 1 C.tangent) i = _
  rw [originalGradedDeterminantWeight_coordinates n s 1 zero_lt_one C.tangent C.tangent_eq]
  rcases signContentGrading_values (signedContent μ) i with hi | hi | hi <;>
    rw [hi] <;> norm_num [gradingSign]

/-- Every ambient row variation is expressed in the same original Cartan
after the actual coarse noncompact shift and integral determinant twist. -/
def coarseContentTwistedWeight (ν : Fin n → ℤ) : C.Weight :=
  let w : C.Weight := originalNativeCompactWeight n (fun i ↦ (ν i : ℂ))
  w - C.noncompactShift + κ

theorem coarseContentTwistedWeight_coordinates (ν : Fin n → ℤ) (i : Fin n) :
    ψ (coarseContentTwistedWeight n μ hμ hc C ν) i =
      (ν i : ℂ) - (symplecticRadicalWeightCoefficient s i : ℂ) +
        ((n + 1 : ℕ) : ℂ) * (gradingSign (s i) : ℂ) := by
  unfold coarseContentTwistedWeight
  simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply,
    originalNativeCompactWeight_coordinates]
  rw [coarseContent_noncompactShift_coordinates n μ hμ hc C i,
    coarseDeterminantWeight_coordinates n μ hμ hc C i]

theorem coarseContentTwistedWeight_positive (ν : Fin n → ℤ) (i : Fin n) (hi : s i = 1) :
    ψ (coarseContentTwistedWeight n μ hμ hc C ν) i =
      (ν i : ℂ) + (contentLevelIndexSet s (-1)).card := by
  rw [coarseContentTwistedWeight_coordinates n μ hμ hc C ν i,
    coarse_radical_coefficient_positive s (signContentGrading_values _) i hi, hi]
  norm_num [gradingSign] <;> push_cast <;> ring

theorem coarseContentTwistedWeight_negative (ν : Fin n → ℤ) (i : Fin n) (hi : s i = -1) :
    -(ψ (coarseContentTwistedWeight n μ hμ hc C ν) i) =
      -(ν i : ℂ) + (contentLevelIndexSet s 1).card := by
  rw [coarseContentTwistedWeight_coordinates n μ hμ hc C ν i,
    coarse_radical_coefficient_negative s (signContentGrading_values _) i hi, hi]
  norm_num [gradingSign] <;> push_cast <;> ring

theorem coarseContentTwistedWeight_zero (ν : Fin n → ℤ) (i : Fin n) (hi : s i = 0) :
    ψ (coarseContentTwistedWeight n μ hμ hc C ν) i =
      (ν i : ℂ) - ((contentLevelIndexSet s 1).card -
        ((contentLevelIndexSet s (-1)).card : ℂ)) := by
  rw [coarseContentTwistedWeight_coordinates n μ hμ hc C ν i,
    coarse_radical_coefficient_zero s (signContentGrading_values _) i hi, hi]
  norm_num [gradingSign] <;> push_cast <;> ring

/-- The merged positive factor row has its exact original native
coordinate after the actual noncompact shift and determinant twist. -/
theorem coarseContentTwistedWeight_top_coordinate (ν : Fin n → ℤ)
    (i : Fin (contentLevelIndexSet s 1).card) :
    ψ (coarseContentTwistedWeight n μ hμ hc C ν) (contentLevelIndex s 1 i) =
      ((contentLocalTwistedWeight s 1 ν).top i : ℂ) := by
  rw [coarseContentTwistedWeight_positive n μ hμ hc C ν _ (contentLevelIndex_level s 1 i),
    coarse_contentLocalTwistedWeight_top s (signContentGrading_values _) ν i]
  simp only [Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_natCast]

/-- The merged negative factor row has the contragredient sign in the
original native coordinate. -/
theorem coarseContentTwistedWeight_bottom_coordinate (ν : Fin n → ℤ)
    (i : Fin (contentLevelIndexSet s (-1)).card) :
    ψ (coarseContentTwistedWeight n μ hμ hc C ν) (contentNegativeLevelIndex s 1 i) =
      -((contentLocalTwistedWeight s 1 ν).bottom i : ℂ) := by
  apply neg_injective
  rw [neg_neg, coarseContentTwistedWeight_negative n μ hμ hc C ν _
    (contentNegativeLevelIndex_level s 1 i),
    coarse_contentLocalTwistedWeight_bottom s (signContentGrading_values _) ν i]
  simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_intCast, Complex.ofReal_natCast]

/-- Every native complementary coordinate is unchanged when the
ambient integral row is fixed off the two nonzero coarse levels. -/
theorem coarseContentTwistedWeight_complement_coordinates (ν : Fin n → ℤ)
    (hout : ∀ i, |s i| ≠ 1 → ν i = μ i)
    (i : Fin (contentLocalComplementSet s 1).card) :
    ψ (coarseContentTwistedWeight n μ hμ hc C ν)
        ((contentLocalProductAxes s 1 zero_lt_one).symm (.inr i)) =
      ψ (coarseContentTwistedWeight n μ hμ hc C μ)
        ((contentLocalProductAxes s 1 zero_lt_one).symm (.inr i)) := by
  rw [coarseContentTwistedWeight_coordinates n μ hμ hc C ν _,
    coarseContentTwistedWeight_coordinates n μ hμ hc C μ _,
    hout _ (contentLocalProductAxes_complement s 1 zero_lt_one i)]

/-- The coarse twisted weight relative to the starting weight of the selected datum. -/
theorem coarseContentTwistedWeight_shift

    {X : HC.{0} (splitSymplecticPresentation n).pair} {weight lambdaA : C.Weight}
    (Z : ABPTV.CorrespondingLeviDatum C X weight lambdaA)
    (ν : Fin n → ℤ) :
    let wν : C.Weight := originalNativeCompactWeight n (fun i ↦ (ν i : ℂ))
    coarseContentTwistedWeight n μ hμ hc C ν = (Z.lowestWeight + (wν - weight)) + κ := by
  intro wν
  have hz : Z.lowestWeight = weight - C.noncompactShift := eq_sub_iff_add_eq.mpr Z.weight_shift.symm
  change wν - C.noncompactShift + κ = _
  rw [hz]
  abel

theorem coarseContentTwistedWeight_selected

    {X : HC.{0} (splitSymplecticPresentation n).pair} {lambdaA : C.Weight}
    (Z : ABPTV.CorrespondingLeviDatum C X
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) lambdaA)
    (ν : Fin n → ℤ) :
    let wν : C.Weight := originalNativeCompactWeight n (fun i ↦ (ν i : ℂ))
    let wμ : C.Weight := originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
    coarseContentTwistedWeight n μ hμ hc C ν =
      (Z.lowestWeight + (wν - wμ)) + κ :=
  coarseContentTwistedWeight_shift n μ hμ hc C Z ν

end ClassicalFPP.SectionFour
