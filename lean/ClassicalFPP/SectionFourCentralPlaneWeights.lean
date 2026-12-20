import ClassicalFPP.SectionFourCentralContents
import ClassicalFPP.SectionFourOriginalCompactWeightData
import ClassicalFPP.SectionFourOriginalCompactRho

/-! Evaluation on the paired original compact Cartan directions. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The original Cartan direction having coordinates +1 and -1 on a
mirrored pair of positions. -/
def centralPairedCartanDirection {n : ℕ} (i : Fin n) : originalNativeCompactCartan n :=
  originalNativeCompactCartanBasis n i - originalNativeCompactCartanBasis n i.rev

/-- The actual compact weight evaluates to 2 and its compact infinitesimal
parameter evaluates to 1 on each paired Cartan direction. -/
theorem central_normal_paired_Cartan_weights {n s j b : ℕ} (μ : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (i : Fin n) (hi : i.val < s) :
    originalNativeCompactWeight n (fun a ↦ (μ a : ℂ)) (centralPairedCartanDirection i) = 2 ∧
      originalNativeCompactWeight n (fun a ↦ ((signedContent μ a : ℝ) : ℂ))
        (centralPairedCartanDirection i) = 1 := by
  have hi' : n - s ≤ i.rev.val := by simp only [Fin.val_rev]; omega
  have hμi : μ i = 1 := by rw [hform, if_pos (by omega)]
  have hμr : μ i.rev = -1 := by
    rw [hform, if_neg (by omega), if_neg (by omega)]
  have hci : signedContent μ i = 1 / 2 := by
    rw [central_normal_signedContent μ hlen hform, if_pos hi]
  have hcr : signedContent μ i.rev = -1 / 2 := by
    rw [central_normal_signedContent μ hlen hform, if_neg (by omega), if_neg (by omega)]
  have he (v : Fin n → ℂ) :
      originalNativeCompactWeight n v (centralPairedCartanDirection i) = v i - v i.rev := by
    rw [centralPairedCartanDirection, map_sub]
    change originalNativeCompactWeightCoordinates n (originalNativeCompactWeight n v) i -
      originalNativeCompactWeightCoordinates n (originalNativeCompactWeight n v) i.rev = _
    rw [originalNativeCompactWeight_coordinates]
  constructor
  · rw [he, hμi, hμr]
    norm_num
  · rw [he, hci, hcr]
    norm_num

end ClassicalFPP.SectionFour
