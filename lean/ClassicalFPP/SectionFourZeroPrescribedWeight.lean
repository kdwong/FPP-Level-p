import ClassicalFPP.SectionFourZeroFactorWeights
import ClassicalFPP.SectionFourZeroFibreCompactParameter
import ClassicalFPP.SectionFourOriginalLocalReversalLowest

/-! The prescribed residual compact row of the actual fine selected datum. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

/-- The signed number of nonzero grading axes is the difference of the
positive and negative axis counts. -/
theorem gradingSign_sum_counts {n : ℕ} (c : Fin n → ℝ) :
    (∑ i, gradingSign (c i)) =
      (contentAboveCount c 0 : ℤ) - contentBelowCount c 0 := by
  have hsign (x : ℝ) : gradingSign x =
      (if 0 < x then (1 : ℤ) else 0) - (if x < 0 then (1 : ℤ) else 0) := by
    unfold gradingSign
    split_ifs <;> norm_num at * <;> linarith
  simp only [hsign, Finset.sum_sub_distrib]
  simp only [contentAboveCount, contentBelowCount, Finset.card_eq_sum_ones,
    Finset.sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The lowest-weight identity supplied by Theorem 2.3 gives precisely
the residual row obtained by subtracting the exterior signed count. -/
theorem originalContent_zero_prescribed_coordinates
    (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
    (C : BottomLayerCartan (originalNativeCompactWeightData n)
      (originalContentParabolic n μ hμ hc))
    (ξ : C.Weight)
    (hξ : originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)) = ξ + C.noncompactShift)
    (j : Fin (contentLevelIndexSet (signedContent μ) 0).card) :
    originalNativeCompactWeightCoordinates n ξ (contentLevelIndex (signedContent μ) 0 j) =
      (zeroContentFibreWeight μ j : ℂ) := by
  let i := contentLevelIndex (signedContent μ) 0 j
  have hw := congrArg (fun w : C.Weight ↦ originalNativeCompactWeightCoordinates n w i) hξ
  rw [originalNativeCompactWeight_coordinates, map_add, Pi.add_apply,
    originalContent_noncompactShift_coordinates n μ hμ hc C,
    symplecticRadicalWeightCoefficient_zero (signedContent μ) i
      (contentLevelIndex_level (signedContent μ) 0 j), gradingSign_sum_counts] at hw
  change originalNativeCompactWeightCoordinates n ξ i =
    ((μ i - ((contentAboveCount (signedContent μ) 0 : ℤ) -
      contentBelowCount (signedContent μ) 0) : ℤ) : ℂ)
  push_cast at hw ⊢
  exact eq_sub_of_add_eq hw.symm

end ClassicalFPP.SectionFour
