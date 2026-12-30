import AlgebraicFPP.Symplectic.LowestInCoordinates
import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourSelectedZeroFactor
import AlgebraicFPP.Symplectic.SplitRetainedCharacter
import ClassicalFPP.SectionFourZeroFactorLowest
import ClassicalFPP.SectionFourZeroPrescribedWeight

/-! The prescribed lowest compact type on the retained factor. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)
  (hc : F ∘ signedContent μ ≠ 0)
local notation "c" => F ∘ signedContent μ
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "Q" => contentTransformParabolic n μ hμ F hm ho hc
local notation "C" => contentTransformBottomLayerCartan n μ hμ F hm ho hc
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "ax" => zeroContentProductAxes c
local notation "c₁" => c ∘ (ax).symm ∘ Sum.inl
local notation "c₂" => c ∘ (ax).symm ∘ Sum.inr
local notation "h₂" => zeroContentProductAxes_zero_grading c

variable {X : HC.{0} (splitSymplecticPresentation n).pair}
variable (Z : ABPTV.CorrespondingLeviDatum
    (contentTransformBottomLayerCartan n μ hμ F hm ho hc) X
   
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))))
  (S : SelectedFactors μ hμ F hm ho hc Z)
local notation "Y₀" => zeroGradeObject (c₂) (h₂) S.W S.W_harishChandra
local notation "ν" => retainedRow μ F
local notation "hν" => retainedRow_antitone μ F hμ
local notation "D₀" => originalNativeCompactWeightData r
local notation "P₀" => splitSymplecticPresentation r

theorem weight (j : Fin r) :
    originalNativeCompactWeightCoordinates n Z.lowestWeight (contentLevelIndex c 0 j) =
      ((ν) j : ℂ) := by
  let i := contentLevelIndex c 0 j
  have hw := congrArg (fun w : (C).Weight ↦ originalNativeCompactWeightCoordinates n w i)
    (show (ωμ) = Z.lowestWeight + (C).noncompactShift from Z.weight_shift)
  rw [originalNativeCompactWeight_coordinates, map_add, Pi.add_apply,
    contentTransform_noncompactShift_coordinates n μ hμ F hm ho hc C,
    symplecticRadicalWeightCoefficient_zero c i (contentLevelIndex_level c 0 j),
    gradingSign_sum_counts] at hw
  change originalNativeCompactWeightCoordinates n Z.lowestWeight i =
    ((μ i - ((contentAboveCount c 0 : ℤ) - contentBelowCount c 0) : ℤ) : ℂ)
  push_cast at hw ⊢
  exact eq_sub_of_add_eq hw.symm

open private compact_minimum_of_transport from ClassicalFPP.SectionFourSelectedZeroFactor

set_option allowUnsafeReducibility true in
attribute [local reducible] zeroGradeModule

private theorem retained_row_weight :
    originalNativeCompactWeightCoordinates n Z.lowestWeight ∘ (ax).symm ∘ Sum.inr =
      (fun i : Fin r ↦ ((ν) i : ℂ)) := by
  funext i
  rw [Function.comp_apply, Function.comp_apply, zeroContentProductAxes_zero]
  exact weight μ hμ F hm ho hc Z i

/-- The zero block of the selected Levi is irreducible. Its prescribed
compact type has the shifted restriction of the original highest weight. -/
theorem lowest :
    (ABPTV.inCoordinates (P₀) (Y₀)).IsIrreducible ∧
    ∃ δ : CompactType (compactSymplecticCoordinateAlgebra r),
      (D₀).IsLowest (ABPTV.inCoordinates (P₀) (Y₀)).coaction δ ∧
      (D₀).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ ((ν) i : ℂ))) := by
  refine ⟨zeroGradeObject_irreducible (c₂) (h₂) S.W S.W_harishChandra S.W_irreducible, ?_⟩
  apply lowest_on_zeroGradeObject (c₂) (h₂) S.W S.W_harishChandra (ν)
  let W := S.W.V
  let U := S.Y.V
  let minType := originalAdapted_zeroFactor_lowest (U := U) (W := W) n μ hμ c hc
    (originalContentTransform_adapted n μ hμ F hm ho) (C)
  exact compact_minimum_of_transport
    (zeroGradeObject_compactAction (c₂) (h₂) S.W S.W_harishChandra)
    (zeroGradeCompactType (c₂) (h₂))
    (fun d σ ↦ (D₀).IsLowest (V := W) d σ)
    (fun σ y ↦ (D₀).IsHighestWeight σ (originalNativeCompactWeight r y))
    («r» := fun σ ↦ σ.Occurs S.W.coaction)
    (retained_row_weight μ hμ F hm ho hc Z)
    (minType S.Y.coaction S.W.coaction Z.inducing S.E S.E_bijective Z.lowestType Z.lowestWeight Z.lowest)

end Retained

end ClassicalFPP.SectionFour
