import AlgebraicFPP.Symplectic.RelativeSelection
import AlgebraicFPP.HCTheorem23
import ClassicalFPP.SectionFourContentTransformInput
import ClassicalFPP.SectionFourOriginalBottomInput
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourContentStagesRelativeRoots
import ClassicalFPP.SectionFourPacketStagesCorrespondence
import ClassicalFPP.SectionFourContentStagesRho

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)

local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "Wgt" => Module.Dual ℂ (D).h
local notation "Q₁" => originalContentParabolic n μ hμ hc
local notation "Q₂" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "C₁" => originalContentBottomLayerCartan n μ hμ hc
local notation "C₂" => contentTransformBottomLayerCartan n μ hμ F hmono hodd hs
local notation "N" => contentTransformNestedData n μ hμ hc F hmono hodd hs
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
local notation "α₁" => @Sub.sub (Wgt) inferInstance (α) ((Q₁).rhoU.comp (C₁).includeCompact)
local notation "α₂" => @Sub.sub (Wgt) inferInstance (α) ((Q₂).rhoU.comp (C₂).includeCompact)

/-- The outer inducing module occurs in the middle degree of relative
induction from the corresponding fine inducing module. -/
theorem contentTransform_selected_relative_compatibility
    {X : HC.{0} (splitSymplecticPresentation n).pair}
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (hδ : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hweight : (D).IsHighestWeight δ (ωμ))
    (Z₁ : ABPTV.CorrespondingLeviDatum (C₁) X (ωμ) (α))
    (Z₂ : ABPTV.CorrespondingLeviDatum (C₂) X (ωμ) (α)) :
    RelativePacketSubquotient (N) (C₂) (α₂) Z₁.inducing Z₂.inducing := by
  let I := contentTransformBottomLayerInput n μ hμ F hmono hodd hs X δ hX hδ hweight
  exact (N).selected_relative (C₁) (C₂) I Z₁ Z₂ (ABPTV.theorem23 (P))
    (originalContentBottomCartan_isLambdaA n μ hμ hc)
    (originalContentBottomCartan_contains n μ hμ hc)

end ClassicalFPP.SectionFour
