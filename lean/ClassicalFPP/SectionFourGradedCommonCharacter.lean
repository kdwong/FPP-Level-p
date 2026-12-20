import ClassicalFPP.SectionFourGradedDeterminantWeight
import ClassicalFPP.SectionFourCentralWeights

/-! The common determinant character for an arbitrary original grading. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "𝔱" => originalNativeCompactCartan n
local notation "𝔤" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

/-- The distinct positive absolute levels of the grading. -/
def originalPositiveGradingLevels (c : Fin n → ℝ) : Finset ℝ :=
  (Finset.univ.image (fun i ↦ |c i|)).filter (0 < ·)

/-- The product of the prescribed determinant powers over all nonzero levels. -/
def originalGradedCommonDeterminantCharacter (c : Fin n → ℝ) :
    PairCharacter (originalGradedLeviPair n c) :=
  finitePairCharacterProduct (originalPositiveGradingLevels n c)
    (fun a ↦ originalContentLeviDeterminantCharacter n c a)

theorem originalGradedCommonDeterminantCharacter_original (μ : Fin n → ℤ) :
    originalGradedCommonDeterminantCharacter n (signedContent μ) =
      originalCommonDeterminantCharacter n μ := rfl

/-- The actual compact Cartan differential of the common character. -/
def originalGradedCommonDeterminantWeight (c : Fin n → ℝ)
    (t : (𝔱) →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)) : Module.Dual ℂ (𝔱) :=
  (originalGradedCommonDeterminantCharacter n c).differential.toLinearMap.comp
    ((originalGradedLeviPair n c).inclusion.toLinearMap.comp t)

private theorem sum_grading_levels (c : Fin n → ℝ) (i : Fin n) :
    (∑ a ∈ originalPositiveGradingLevels n c,
      if |c i| = a then (c i / a : ℂ) else 0) = (gradingSign (c i) : ℂ) := by
  by_cases hz : c i = 0
  · simp [hz, gradingSign]
  have hm : |c i| ∈ originalPositiveGradingLevels n c :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
      abs_pos.mpr hz⟩
  rw [Finset.sum_eq_single |c i|]
  · rw [if_pos rfl]
    by_cases hp : 0 < c i
    · simp [abs_of_pos hp, ne_of_gt hp, gradingSign_of_pos hp]
    · have hn : c i < 0 := lt_of_le_of_ne (le_of_not_gt hp) hz
      simp [abs_of_neg hn, hz, gradingSign_of_neg hn]
  · intro a _ ha
    exact if_neg (Ne.symm ha)
  · exact fun h ↦ (h hm).elim

variable (c : Fin n → ℝ)
  (t : originalNativeCompactCartan n →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ
    (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c))
  (ht : ∀ T : originalNativeCompactCartan n,
    ((originalGradedLeviPair n c).inclusion (t T) :
      ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) =
    ((T.val : (originalSymplecticCartanPair n).k) :
      ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ))
include n c t ht

theorem originalGradedCommonDeterminantWeight_coordinates (i : Fin n) :
    originalNativeCompactWeightCoordinates n
      (originalGradedCommonDeterminantWeight n c t) i =
        ((n + 1 : ℕ) : ℂ) * (gradingSign (c i) : ℂ) := by
  let Y := (originalGradedLeviPair n c).inclusion
    (t (originalNativeCompactCartanBasis n i))
  change (∑ a ∈ originalPositiveGradingLevels n c,
    (originalContentLeviDeterminantCharacter n c a).differential.toLinearMap) Y = _
  rw [LinearMap.sum_apply]
  calc
    _ = ∑ a ∈ originalPositiveGradingLevels n c, ((n + 1 : ℕ) : ℂ) *
        (if |c i| = a then (c i / a : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact originalGradedDeterminantWeight_coordinates n c a
        (Finset.mem_filter.mp ha).2 t ht i
    _ = _ := by rw [← Finset.mul_sum, sum_grading_levels]

theorem originalGradedCommonDeterminantWeight_eq_sign :
    originalGradedCommonDeterminantWeight n c t = (n + 1 : ℕ) •
      originalNativeCompactWeight n (fun i ↦ ((gradingSign (c i) : ℝ) : ℂ)) := by
  apply originalNativeCompactWeightCoordinates_injective n
  ext i
  simpa only [map_nsmul, originalNativeCompactWeight_coordinates, Pi.smul_apply,
    nsmul_eq_mul, Complex.ofReal_intCast] using
      originalGradedCommonDeterminantWeight_coordinates n c t ht i

theorem originalGradedCommonDeterminantWeight_form (η : Module.Dual ℂ (𝔱)) :
    originalNativeCompactWeightForm n (originalGradedCommonDeterminantWeight n c t) η =
      ((n + 1 : ℕ) : ℝ) *
        (η (originalNativeCompactCartanParameter n (fun i ↦ (gradingSign (c i) : ℝ)))).re := by
  rw [originalGradedCommonDeterminantWeight_eq_sign n c t ht]
  simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
  rw [originalNativeCompactWeightForm_real_evaluation]

end ClassicalFPP.SectionFour
