import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralPairedRhoActual

/-! The fine differential on an actual paired compact circle. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "Q" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)

/-- The half-sum on the actual common Cartan has the same normalization
as the original theta-stable parabolic. -/
theorem centralOriginalPairedCartan_rhoU (i : Fin n) (hi : i.val < s) :
    (G).rhoU (centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi) =
      2 * ((n : ℂ) - s) + 1 := by
  let H := centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi
  let T := originalNativeCartanEquiv n (centralPairedCartanDirection i)
  have he : (G).cartanInParabolic H =
      LieSubalgebra.inclusion ((Q).cartan_le_levi.trans (Q).levi_le_parabolic) T := by
    apply Subtype.ext
    change H.val = T.val
    exact (originalNativeCartanEquiv_include n (centralPairedCartanDirection i)).symm
  have ht := (Q).leviRhoUCharacter_restrict T
  change (1 / 2 : ℂ) * LinearMap.trace ℂ (Q).u ((Q).radicalAction
    (LieSubalgebra.inclusion ((Q).cartan_le_levi.trans (Q).levi_le_parabolic) T)) =
      (Q).rhoU T at ht
  change (1 / 2 : ℂ) * LinearMap.trace ℂ (Q).u ((Q).radicalAction
    ((G).cartanInParabolic H)) = _
  rw [he, ht]
  exact centralOriginalPaired_rhoU s hpos μ hμ hlen hform i hi

/-- The required fine differential agrees numerically with the lowest
weight of the selected Levi representation on every paired circle. -/
theorem centralOriginalPairedCartan_fine_differential (i : Fin n) (hi : i.val < s) :
    ((G).lambda - (G).rhoU)
        (centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi) =
      -2 * ((n : ℂ) - s) := by
  have hlam := (centralOriginalPairedCartan_parameters
    s hs hpos μ hμ hlen hform i hi).1
  have hρ := centralOriginalPairedCartan_rhoU
    s hs hpos μ hμ hlen hform i hi
  rw [LinearMap.sub_apply, hlam, hρ]
  ring

private theorem paired_compact_weight_evaluation
    (ξ : Module.Dual ℂ (originalNativeCompactCartan n)) (i : Fin n) :
    ξ (centralPairedCartanDirection i) =
      originalNativeCompactWeightCoordinates n ξ i -
        originalNativeCompactWeightCoordinates n ξ i.rev := by
  simp only [centralPairedCartanDirection, originalNativeCompactWeightCoordinates]
  exact map_sub ξ _ _

/-- On an actual paired circle, the selected Levi lowest weight is exactly
the fine differential prescribed by SR--V Proposition 4.1. -/
theorem centralOriginalSelectedLevi_paired_fine_differential
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hweight : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (i : Fin n) (hi : i.val < s) :
    ((originalContentBottomLayerInput n μ hμ
      (central_signedContent_ne_zero s hpos μ hlen hform)
      X δ hX hlow hweight).selectedLevi h23).lowestWeight
        ((G).compactLift (centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi)) =
      ((G).lambda - (G).rhoU)
        (centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi) := by
  let Z := (originalContentBottomLayerInput n μ hμ
    (central_signedContent_ne_zero s hpos μ hlen hform)
    X δ hX hlow hweight).selectedLevi h23
  have hw := centralOriginalSelectedLevi_paired_lowestWeight
    s hpos μ hμ hlen hform h23 X δ hX hlow hweight i hi
  have hfine := centralOriginalPairedCartan_fine_differential
    s hs hpos μ hμ hlen hform i hi
  rw [centralOriginalPairedCartan_compactLift]
  calc
    Z.lowestWeight (centralPairedCartanDirection i) =
        originalNativeCompactWeightCoordinates n Z.lowestWeight i -
          originalNativeCompactWeightCoordinates n Z.lowestWeight i.rev :=
      paired_compact_weight_evaluation Z.lowestWeight i
    _ = -2 * ((n : ℂ) - s) := hw
    _ = ((G).lambda - (G).rhoU)
          (centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi) := hfine.symm

end ClassicalFPP.SectionFour
