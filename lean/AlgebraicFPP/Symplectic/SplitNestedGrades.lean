import AlgebraicFPP.Symplectic.SplitGradingDifference
import ClassicalFPP.SectionFourContentStagesRelativeSelection
import AlgebraicFPP.Symplectic.GradedSummandPairs

/-! The parabolic of the retained symplectic factor in the larger Levi. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained
set_option maxRecDepth 4096

theorem compose_odd (F : ℝ → ℝ) (ho : ∀ x, F (-x) = -F x)
    (G : ℝ → ℝ) (go : ∀ x, G (-x) = -G x) (x : ℝ) :
    (G ∘ F) (-x) = -(G ∘ F) x := by
  rw [Function.comp_apply, Function.comp_apply, ho, go]

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
  (F : ℝ → ℝ) (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)
  (G : ℝ → ℝ) (gm : Monotone G) (go : ∀ x, G (-x) = -G x)
local notation "d" => F ∘ signedContent μ
local notation "c" => (G ∘ F) ∘ signedContent μ
local notation "cm" => gm.comp hm
local notation "co" => compose_odd F ho G go
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "ν" => retainedRow μ (G ∘ F)
local notation "hν" => retainedRow_antitone μ (G ∘ F) hμ
local notation "u" => F ∘ signedContent (ν)
local notation "a₀" => contentLevelIndex c 0
local notation "e" => zeroFirstProductAxes c
local notation "c₁" => c ∘ (e).symm ∘ Sum.inr
local notation "Pₑ" => originalGradedLeviPair k (c₁)
local notation "Lₑ" => originalGradedLevi k (c₁)
local notation "E" => zeroFactorProductLieEquiv c

include hμ hm ho gm go in
theorem inner_grading (i : Fin r) : (d) ((a₀) i) = (u) i := by
  change F (signedContent μ ((a₀) i)) = F (signedContent (ν) i)
  exact congrArg F (congrFun (retainedRow_content μ (G ∘ F) hμ (cm) (co)) i).symm

variable (hd : (F ∘ signedContent μ) ≠ 0) (hc : ((G ∘ F) ∘ signedContent μ) ≠ 0)
local notation "R" => contentTransformParabolic n μ hμ F hm ho hd
local notation "Q" => contentTransformParabolic n μ hμ (G ∘ F) (cm) (co) hc
local notation "C" => contentTransformBottomLayerCartan n μ hμ F hm ho hd
local notation "B" => contentTransformBottomLayerCartan n μ hμ (G ∘ F) (cm) (co) hc
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))

/-- The normalized relative parabolic of the two content gradings. -/
def nested : NestedNormalizedParabolicData (R) (Q) :=
  adaptedGradingNestedData n μ hμ G gm go d hd hc
    (originalContentTransform_adapted n μ hμ F hm ho)
    (originalContentTransform_adapted n μ hμ (G ∘ F) (cm) (co))

local notation "N" => nested μ hμ F hm ho G gm go hd hc

/-- Both inducing representations are selected from the same lowest compact type. -/
theorem relative {X : HC.{0} (splitSymplecticPresentation n).pair}
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hl : (originalNativeCompactWeightData n).IsLowest
      (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (ht : (originalNativeCompactWeightData n).IsHighestWeight δ (ωμ))
    (Z : ABPTV.CorrespondingLeviDatum (C) X (ωμ) (α))
    (V : ABPTV.CorrespondingLeviDatum (B) X (ωμ) (α)) :
    RelativePacketSubquotient (N) (B) (@Sub.sub (Module.Dual ℂ (originalNativeCompactWeightData n).h)
      inferInstance (α) ((Q).rhoU.comp (B).includeCompact))
      Z.inducing V.inducing := by
  let J := contentTransformBottomLayerInput n μ hμ (G ∘ F) (cm) (co) hc X δ hX hl ht
  exact (N).selected_relative (C) (B) J Z V (ABPTV.theorem23 (originalSymplecticCartanPair n))
    (contentTransformBottomCartan_isLambdaA n μ hμ F hm ho hd)
    (contentTransformBottomCartan_contains n μ hμ F hm ho hd)

variable (hu : (F ∘ signedContent (retainedRow μ (G ∘ F))) ≠ 0)
local notation "U" => contentTransformParabolic r (ν) (hν) F hm ho hu
local notation "T" => contentTransformBottomLayerCartan r (ν) (hν) F hm ho hu
local notation "β" => originalNativeCompactWeight r (fun i ↦ (signedContent (ν) i : ℂ))
local notation "ων" => originalNativeCompactWeight r (fun i ↦ ((ν) i : ℂ))

/-- The relative grading is supported on the zero block. -/
def summand (hfix : ∀ x, G x ≠ 0 → G x = x) : GradedSummand (R) (Q) (U) (Pₑ) where
  group := coordinates c
  lie := E
  full := identifies c
  difference := grading_difference c d u (fun i hi ↦ (hfix _ hi).symm)
    (inner_grading μ hμ F hm ho G gm go)

end Retained

end ClassicalFPP.SectionFour
