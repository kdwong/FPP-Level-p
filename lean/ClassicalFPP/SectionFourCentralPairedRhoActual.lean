import ClassicalFPP.SectionFourCentralPairedRhoCoefficient
import ClassicalFPP.SectionFourGradedRhoTrace

/-! The actual original nilradical half-sum on each paired compact circle. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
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

local notation "Q" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "E" => originalNativeCartanEquiv n
local notation "ψ" => originalNativeCompactWeightCoordinates n

/-- The actual theta-stable nilradical half-sum evaluates to `2(n-s)+1`
on each paired compact direction. -/
theorem centralOriginalPaired_rhoU (i : Fin n) (hi : i.val < s) :
    (Q).rhoU (E (centralPairedCartanDirection i)) =
      2 * ((n : ℂ) - s) + 1 := by
  let hc := central_signedContent_ne_zero s hpos μ hlen hform
  have hρ := central_normal_paired_rho_coefficients μ hlen hform i hi
  have hci : signedContent μ i = 1 / 2 := by
    rw [central_normal_signedContent μ hlen hform, if_pos hi]
  have hcr : signedContent μ i.rev = -(1 / 2 : ℝ) := by
    rw [central_normal_signedContent μ hlen hform]
    have hr : n - s ≤ i.rev.val := by simp only [Fin.val_rev]; omega
    rw [if_neg (by omega), if_neg (by omega)]
    norm_num
  have hp := originalAdaptedGrading_rhoU_coordinates n μ hμ
    (signedContent μ) hc (originalContentGrading_adapted n μ hμ) i
  have hn := originalAdaptedGrading_rhoU_coordinates n μ hμ
    (signedContent μ) hc (originalContentGrading_adapted n μ hμ) i.rev
  change ψ ((Q).rhoU.comp (E).toLinearMap) i = _ at hp
  change ψ ((Q).rhoU.comp (E).toLinearMap) i.rev = _ at hn
  have hpr : ψ ((Q).rhoU.comp (E).toLinearMap) i =
      (n : ℂ) - s + 1 / 2 := by
    rw [hp]
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) hρ.1
    norm_num at h ⊢
    exact h
  have hnr : ψ ((Q).rhoU.comp (E).toLinearMap) i.rev =
      -((n : ℂ) - s + 1 / 2) := by
    rw [hn]
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) hρ.2
    norm_num at h ⊢
    exact h
  have he : (Q).rhoU (E (centralPairedCartanDirection i)) =
      ψ ((Q).rhoU.comp (E).toLinearMap) i -
        ψ ((Q).rhoU.comp (E).toLinearMap) i.rev := by
    simp only [centralPairedCartanDirection, originalNativeCompactWeightCoordinates,
      map_sub]
    change (Q).rhoU (E (originalNativeCompactCartanBasis n i) -
        E (originalNativeCompactCartanBasis n i.rev)) =
      (Q).rhoU (E (originalNativeCompactCartanBasis n i)) -
        (Q).rhoU (E (originalNativeCompactCartanBasis n i.rev))
    exact map_sub _ _ _
  rw [he, hpr, hnr]
  ring

end ClassicalFPP.SectionFour
