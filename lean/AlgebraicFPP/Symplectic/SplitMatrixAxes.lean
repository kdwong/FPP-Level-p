import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourContentTransformParameterShift
import AlgebraicFPP.Symplectic.SingleBlockFrame

/-! Restriction of the compact highest weight to the diagonal matrix
units in a signed level. The negative row has the dual order. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
local notation "c" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "𝒞" => contentTransformBottomLayerCartan n μ hμ F hmono hodd hs
local notation "χ" => originalGradedCommonDeterminantCharacter n c
local notation "K" => pairCharacterCartanShift (Q) (χ)
local notation "ψ" => originalNativeCompactWeightCoordinates n
local notation "e" => (originalNativeCartanEquiv n).toLinearMap

variable (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => p + q
local notation "axes" => contentLocalProductAxes c a ha
local notation "σ" => contentLocalNativeHeightOrder c a ha μ hμ
local notation "E" => contentLocalNativeOrderedProductLieEquiv c a ha μ hμ
local notation "r" => contentLocalNativeOrderedCartan c a ha μ hμ

local notation "ι" => (σ).trans (finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin m).symm
local notation "ω" => contentTransformTwistedWeight n μ hμ F hmono hodd hs (𝒞) μ
local notation "η" => contentLocalTwistedWeight c a μ
local notation "Iₐ" => productMatrixCartanInclusion (Q) m (E) (r) rfl
local notation "A" => fun i : Fin m ↦ (originalNativeCartanEquiv n).symm ((Iₐ) (matrixDiagonalUnit m i))

theorem split_axis_full (i : Fin m) :
    (𝒞).includeCompact ((A) i) = (Iₐ) (matrixDiagonalUnit m i) := by
  rw [contentTransformCartan_includeCompact_eq]
  exact (originalNativeCartanEquiv n).apply_symm_apply _

theorem split_axis_matrix (i : Fin m) :
    LieSubalgebra.inclusion (Q).cartan_le_levi ((𝒞).includeCompact ((A) i)) =
      (E) (single i i 1,0) := by
  rw [split_axis_full]
  change (E) ((matrixDiagonalUnit m i).val,0) = _
  rw [matrixDiagonalUnit_coe]

theorem split_axis_evaluation
    (w : Module.Dual ℂ (originalNativeCompactCartan n)) (i : Fin m) :
    w ((A) i) = (compactFactorSigns p q ((σ) i) : ℂ) *
      ψ w ((axes).symm (.inl ((σ) i))) := by
  let f := w.comp (originalNativeCartanEquiv n).symm.toLinearMap
  have h : f.comp (e) = w := LinearMap.ext fun t ↦ congrArg w
    ((originalNativeCartanEquiv n).symm_apply_apply t)
  have he := originalNativeOrdered_parameter_row_coordinates c a ha μ hμ hs
    (originalContentTransform_adapted n μ hμ F hmono hodd) f i
  rw [originalNativeFullWeightBasis_repr_compact,h] at he
  exact he

theorem split_twisted_row (i : Fin m) :
    (ω) ((A) i) = (η).rowEntry ((ι) i) := by
  refine (split_axis_evaluation n μ hμ F hmono hodd hs a ha (ω) i).trans ?_
  change (compactFactorSigns p q ((σ) i) : ℂ) * ψ (ω) ((axes).symm (.inl ((σ) i))) =
    (η).rowEntry ((finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin m).symm ((σ) i))
  obtain ⟨u,hu⟩ := (finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin m).surjective ((σ) i)
  rw [← hu,Equiv.symm_apply_apply]
  cases u with
  | inl j =>
    rw [contentLocalProductAxes_top,
      contentTransformTwistedWeight_top_coordinate n μ hμ F hmono hodd hs (𝒞) a ha μ]
    simp [compactFactorSigns,compactFactorSignedLevel,UnitaryWeight.rowEntry]
  | inr j =>
    rw [contentLocalProductAxes_bottom,
      contentTransformTwistedWeight_bottom_coordinate n μ hμ F hmono hodd hs (𝒞) a ha μ]
    simp [compactFactorSigns,compactFactorSignedLevel,UnitaryWeight.rowEntry]

end ClassicalFPP.SectionFour
