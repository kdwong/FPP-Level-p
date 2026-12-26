import ClassicalFPP.SectionFourCoarseBottomLayer
import ClassicalFPP.SectionFourOriginalBottomInput

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "t" => originalNativeCompactCartan n

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "Q" => coarseContentParabolic n μ hμ hc
local notation "C" => coarseContentBottomLayerCartan n μ hμ hc
local notation "ω" => originalNativeCompactWeight n

theorem coarseContentBottomCartan_isLambdaA :
    (C).IsLambdaA (ω (fun i ↦ (μ i : ℂ))) (ω (fun i ↦ (signedContent μ i : ℂ))) := by
  simpa only [BottomLayerCartan.Weight, BottomLayerCartan.IsLambdaA, BottomLayerCartan.IsProjection,
    BottomLayerCartan.Dominant, BottomLayerCartan.IsRealWeight,
    BottomLayerCartan.rho, BottomLayerCartan.root, coarseContentBottomLayerCartan,
    originalAdaptedBottomLayerCartan, originalContentBottomLayerCartan,
    coarseContentParabolic, originalAdaptedGradingParabolic, originalContentParabolic]
    using originalContentBottomCartan_isLambdaA n μ hμ hc

theorem coarseContentBottomCartan_contains :
    (C).ContainsLambdaAParabolic (ω (fun i ↦ (signedContent μ i : ℂ))) := by
  intro α hα
  apply signContentGrading_root_nonnegative n (signedContent μ) α
  exact (originalNativeCompactWeightForm_full_root n (signedContent μ) α) ▸ hα

/-- The supplied Theorem 2.3 applies directly to the merged unitary Levi. -/
def coarseContentBottomLayerInput {V : Type} [AddCommGroup V] [Module ℂ V]
    (X : HarishChandraAction (P) V) (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : X.IsIrreducible) (hlow : (D).IsLowest X.compactAction δ)
    (hδ : (D).IsHighestWeight δ (ω (fun i ↦ (μ i : ℂ)))) : BottomLayerInput (C) X where
  lowestType := δ
  weight := ω (fun i ↦ (μ i : ℂ))
  lambdaA := ω (fun i ↦ (signedContent μ i : ℂ))
  irreducible := hX
  lowest := hlow
  highest := hδ
  dominant := originalCompactDominant_of_antitone_anyParabolic n (C) μ hμ
  projection := coarseContentBottomCartan_isLambdaA n μ hμ hc
  contains := coarseContentBottomCartan_contains n μ hμ hc

end ClassicalFPP.SectionFour
