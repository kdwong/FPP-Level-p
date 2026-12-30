import AlgebraicFPP.Symplectic.RelativeSelectedLift
import AlgebraicFPP.Symplectic.SplitLevelNesting
import ClassicalFPP.SectionFourCompactLeviLevelCoordinates

/-! The fixed outer constituent lifts through normalized subquotients
at the intermediate parabolic which splits a chosen signed level. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


namespace LevelRefinement

open Langlands.HarishChandra

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
  (F : ℝ → ℝ) (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0) (a : ℝ) (ha : 0 < a)
local notation "G" => refineLevel F a
local notation "gm" => monotone hm a
local notation "go" => odd ho a
local notation "ht" => refine_ne_zero μ F ho hs a ha
local notation "s" => F ∘ signedContent μ
local notation "t" => refineLevel F a ∘ signedContent μ
local notation "R" => contentTransformParabolic n μ hμ G gm go ht
local notation "Q" => contentTransformParabolic n μ hμ F hm ho hs
local notation "C₁" => contentTransformBottomLayerCartan n μ hμ G gm go ht
local notation "C₂" => contentTransformBottomLayerCartan n μ hμ F hm ho hs

variable {X : HC.{0} (splitSymplecticPresentation n).pair}
  (δ : CompactType (compactSymplecticCoordinateAlgebra n))
  (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
  (hδ : (originalNativeCompactWeightData n).IsLowest
    (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
  (hw : (originalNativeCompactWeightData n).IsHighestWeight δ
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
local notation "ω" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
local notation "I₁" => contentTransformBottomLayerInput n μ hμ G gm go ht X δ hX hδ hw
local notation "I₂" => contentTransformBottomLayerInput n μ hμ F hm ho hs X δ hX hδ hw
local notation "Z₁" => (I₁).selectedLevi h23
local notation "Z₂" => (I₂).selectedLevi h23

theorem selected_level_lifts (N : NestedNormalizedParabolicData (R) (Q)) :
    N.relative.LiftsFromSubquotients (Z₂).inducing (Z₁).inducing :=
  N.selected_lifts (C₁) (C₂) (I₂) (Z₁) (Z₂) h23 (I₁).projection (I₁).contains
    (compactLeviComplexCoordinate_connected n (t))

end LevelRefinement
end ClassicalFPP.SectionFour
