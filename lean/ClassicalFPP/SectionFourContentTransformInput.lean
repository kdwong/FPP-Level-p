import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourContentTransformGrading
import ClassicalFPP.SectionFourCoarseBottomInput

/-! Canonical original bottom-layer input for odd monotone content coarsenings. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "ω" => originalNativeCompactWeight n

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)

include F hodd hs in
private theorem contentTransform_input_ne_zero : signedContent μ ≠ 0 := by
  have hzero : F 0 = 0 := by have h := hodd 0; rw [neg_zero] at h; linarith
  intro he
  apply hs
  funext i
  simp [Function.comp_apply, he, hzero]

/-- The actual proper original parabolic of a nonzero odd monotone coarsening. -/
def contentTransformParabolic :=
  originalAdaptedGradingParabolic n μ hμ (F ∘ signedContent μ) hs
    (originalContentTransform_adapted n μ hμ F hmono hodd)

/-- Its Cartan, invariant form and positive roots remain the original ones. -/
def contentTransformBottomLayerCartan : BottomLayerCartan (D)
    (contentTransformParabolic n μ hμ F hmono hodd hs) :=
  originalAdaptedBottomLayerCartan n μ hμ (F ∘ signedContent μ) hs
    (originalContentTransform_adapted n μ hμ F hmono hodd)

local notation "C" => contentTransformBottomLayerCartan n μ hμ F hmono hodd hs

theorem contentTransformBottomCartan_isLambdaA :
    (C).IsLambdaA (ω (fun i ↦ (μ i : ℂ))) (ω (fun i ↦ (signedContent μ i : ℂ))) := by
  simpa only [BottomLayerCartan.Weight, BottomLayerCartan.IsLambdaA, BottomLayerCartan.IsProjection,
    BottomLayerCartan.Dominant, BottomLayerCartan.IsRealWeight,
    BottomLayerCartan.rho, BottomLayerCartan.root, contentTransformBottomLayerCartan,
    originalAdaptedBottomLayerCartan, originalContentBottomLayerCartan,
    contentTransformParabolic, originalAdaptedGradingParabolic, originalContentParabolic]
    using originalContentBottomCartan_isLambdaA n μ hμ
      (contentTransform_input_ne_zero n μ F hodd hs)

theorem contentTransformBottomCartan_contains :
    (C).ContainsLambdaAParabolic (ω (fun i ↦ (signedContent μ i : ℂ))) := by
  intro α hα
  apply contentTransform_root_nonnegative n F hmono hodd (signedContent μ) α
  exact (originalNativeCompactWeightForm_full_root n (signedContent μ) α) ▸ hα

/-- The supplied Theorem 2.3 applies to this constructed original parabolic
without an induction-in-stages or a selected-constituent identification hypothesis. -/
def contentTransformBottomLayerInput
    (X : HC.{0} (splitSymplecticPresentation n).pair) (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (hlow : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hδ : (D).IsHighestWeight δ (ω (fun i ↦ (μ i : ℂ)))) : ABPTV.BottomLayerInput (C) X where
  lowestType := δ
  weight := ω (fun i ↦ (μ i : ℂ))
  lambdaA := ω (fun i ↦ (signedContent μ i : ℂ))
  irreducible := hX
  lowest := hlow
  highest := hδ
  dominant := originalCompactDominant_of_antitone_anyParabolic n (C) μ hμ
  projection := contentTransformBottomCartan_isLambdaA n μ hμ F hmono hodd hs
  contains := contentTransformBottomCartan_contains n μ hμ F hmono hodd hs

end ClassicalFPP.SectionFour
