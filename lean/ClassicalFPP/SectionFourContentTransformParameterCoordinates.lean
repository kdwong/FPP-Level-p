import ClassicalFPP.SectionFourContentSegmentCoordinates
import ClassicalFPP.SectionFourOriginalNativeParameterCoordinates

/-! The actual general linear parameter row in the signed classical root frame. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
  (hvalues : ∀ i, (F ∘ signedContent μ) i = -1 ∨
    (F ∘ signedContent μ) i = 0 ∨ (F ∘ signedContent μ) i = 1)
local notation "s" => F ∘ signedContent μ
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card
local notation "m" => p + q
local notation "Q" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "axes" => contentLocalProductAxes s 1 zero_lt_one
local notation "σ" => contentLocalNativeHeightOrder s 1 zero_lt_one μ hμ
local notation "E" => contentLocalNativeOrderedProductLieEquiv s 1 zero_lt_one μ hμ
local notation "r" => contentLocalNativeOrderedCartan s 1 zero_lt_one μ hμ

/-- The full parameter row on the actual merged unitary factor is precisely
the signed original coordinate on its corresponding classical segment axis. -/
theorem contentTransform_parameter_row_segment_coordinates
    (param ψ : Module.Dual ℂ (Q).C.h) (i : Fin m) :
    productMatrixParameterRow (Q) m (E) (r) rfl ψ i =
      (contentTransformSegmentCoordinates n μ hμ F hmono hodd hs hvalues param).basis.repr ψ
        ((axes).symm (.inl ((σ) i))) := by
  have hrow := originalNativeOrdered_parameter_row_coordinates s 1 zero_lt_one μ hμ hs
    (originalContentTransform_adapted n μ hμ F hmono hodd) ψ i
  apply hrow.trans
  rw [contentTransformSegmentCoordinates_repr]
  have haxis : s ((axes).symm (.inl ((σ) i))) = compactFactorSigns p q ((σ) i) :=
    congrFun (contentLocalProductAxes_factor_grading s 1 zero_lt_one) ((σ) i)
  change _ * (originalNativeFullWeightBasis n).repr ψ _ =
    if s ((axes).symm (.inl ((σ) i))) < 0 then
      -(originalNativeFullWeightBasis n).repr ψ _ else
        (originalNativeFullWeightBasis n).repr ψ _
  rw [haxis]
  obtain ⟨j, hj⟩ := finSumFinEquiv.surjective ((σ) i)
  rw [← hj]
  cases j <;> norm_num [compactFactorSigns, compactFactorSignedLevel]

end ClassicalFPP.SectionFour
