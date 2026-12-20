import ClassicalFPP.SectionFourGradedRhoTrace
import ClassicalFPP.SectionFourContentTransformSelectedWeights

/-! The actual half-sum and prescribed compact weight on the original zero axes. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped BigOperators TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

/-- On a zero grading coordinate the noncompact shift is the signed
count of all nonzero grading coordinates. -/
theorem symplecticRadicalWeightCoefficient_zero {n : ℕ} (c : Fin n → ℝ)
    (i : Fin n) (hi : c i = 0) :
    symplecticRadicalWeightCoefficient c i = ∑ j, gradingSign (c j) := by
  simp [symplecticRadicalWeightCoefficient, hi, gradingSign]

/-- The compact and noncompact root contributions cancel on every zero axis. -/
theorem symplecticFullRadicalCoefficient_zero {n : ℕ} (c : Fin n → ℝ)
    (i : Fin n) (hi : c i = 0) :
    (∑ j, gradingSign (c i - c j)) + symplecticRadicalWeightCoefficient c i = 0 := by
  rw [symplecticRadicalWeightCoefficient_zero c i hi, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [hi, zero_sub]
  unfold gradingSign
  split_ifs <;> norm_num at * <;> linarith

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The actual nilradical half-sum has zero native Cartan coefficient
on every zero grading axis. In particular there is no unitary central
translation on the residual symplectic factor. -/
theorem originalAdaptedGrading_rhoU_zero_coordinate (μ : Fin n → ℤ) (hμ : Antitone μ)
    (c : Fin n → ℝ) (hc : c ≠ 0)
    (hadapt : ∀ α : (originalNativeFullCartan n).root,
      (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
        0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
    (i : Fin n) (hi : c i = 0) :
    originalNativeCompactWeightCoordinates n
      ((originalAdaptedGradingParabolic n μ hμ c hc hadapt).rhoU.comp
        (originalNativeCartanEquiv n).toLinearMap) i = 0 := by
  rw [originalAdaptedGrading_rhoU_coordinates,
    symplecticFullRadicalCoefficient_zero c i hi, Int.cast_zero, mul_zero]

/-- The common determinant twist contributes zero on the zero axes;
the prescribed residual compact coordinate is shifted by exactly the
signed count of the complementary nonzero axes. -/
theorem contentTransformTwistedWeight_zero_coordinate (μ : Fin n → ℤ) (hμ : Antitone μ)
    (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
    (hs : F ∘ signedContent μ ≠ 0)
    (C : BottomLayerCartan (originalNativeCompactWeightData n)
      (contentTransformParabolic n μ hμ F hmono hodd hs))
    (ν : Fin n → ℤ) (i : Fin n) (hi : (F ∘ signedContent μ) i = 0) :
    originalNativeCompactWeightCoordinates n
      (contentTransformTwistedWeight n μ hμ F hmono hodd hs C ν) i =
        (ν i : ℂ) - ((∑ j, gradingSign ((F ∘ signedContent μ) j) : ℤ) : ℂ) := by
  rw [contentTransformTwistedWeight_coordinates,
    symplecticRadicalWeightCoefficient_zero (F ∘ signedContent μ) i hi, hi]
  simp [gradingSign]

end ClassicalFPP.SectionFour
