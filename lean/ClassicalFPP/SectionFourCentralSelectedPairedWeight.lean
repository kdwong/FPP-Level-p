import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralPairedRadical
import ClassicalFPP.SectionFourOriginalLocalReversalLowest
import ClassicalFPP.SectionFourCentralPairedCircleParameter

/-! The actual selected Levi lowest weight on each paired compact circle. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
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

local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "C" => originalContentBottomLayerCartan n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "ω" => originalNativeCompactWeight n

/-- The selected Levi representation supplied by Theorem 2.3 has weight
`-2(n-s)` on every actual paired compact circle. This uses the selected
representation, rather than the original lowest compact type. -/
theorem centralOriginalSelectedLevi_paired_lowestWeight
    (h23 : ABPTV.Theorem23Statement (P))
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hlow : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hweight : (D).IsHighestWeight δ (ω (fun i ↦ (μ i : ℂ))))
    (i : Fin n) (hi : i.val < s) :
    originalNativeCompactWeightCoordinates n
      ((originalContentBottomLayerInput n μ hμ
        (central_signedContent_ne_zero s hpos μ hlen hform)
        X δ hX hlow hweight).selectedLevi h23).lowestWeight i -
      originalNativeCompactWeightCoordinates n
        ((originalContentBottomLayerInput n μ hμ
          (central_signedContent_ne_zero s hpos μ hlen hform)
          X δ hX hlow hweight).selectedLevi h23).lowestWeight i.rev =
        -2 * ((n : ℂ) - s) := by
  let hc := central_signedContent_ne_zero s hpos μ hlen hform
  let C₀ := C
  let L := originalContentBottomLayerInput n μ hμ hc X δ hX hlow hweight
  let Z := L.selectedLevi h23
  have hr := central_normal_paired_radical_coefficients μ hlen hform i hi
  have hμi : μ i = 1 := by rw [hform, if_pos (by omega)]
  have hμr : μ i.rev = -1 := by
    rw [hform, if_neg (by simp only [Fin.val_rev]; omega),
      if_neg (by simp only [Fin.val_rev]; omega)]
  have hcoord (k : Fin n) :
      originalNativeCompactWeightCoordinates n Z.lowestWeight k =
        (μ k : ℂ) - (symplecticRadicalWeightCoefficient (signedContent μ) k : ℂ) := by
    have hshift : ω (fun a ↦ (μ a : ℂ)) =
        Z.lowestWeight + C₀.noncompactShift := Z.weight_shift
    have hw := congrArg (fun ξ ↦ originalNativeCompactWeightCoordinates n ξ k)
      hshift
    have hmap := congrFun ((originalNativeCompactWeightCoordinates n).map_add
      Z.lowestWeight C₀.noncompactShift) k
    have hw' := hw.trans hmap
    simp only [Pi.add_apply, originalNativeCompactWeight_coordinates,
      originalContent_noncompactShift_coordinates n μ hμ hc C₀ k] at hw'
    exact eq_sub_of_add_eq hw'.symm
  change originalNativeCompactWeightCoordinates n Z.lowestWeight i -
    originalNativeCompactWeightCoordinates n Z.lowestWeight i.rev = _
  rw [hcoord i, hcoord i.rev, hr.1, hr.2, hμi, hμr]
  push_cast
  ring

end ClassicalFPP.SectionFour
