import AlgebraicFPP.Symplectic.SplitAxisImage
import AlgebraicFPP.Symplectic.TraceOnMatrixUnits
import ClassicalFPP.SectionFourOriginalRealWeights

/-! On the first native summand the common determinant character
has differential $(n+1)\operatorname{tr}$. -/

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


variable {n : ℕ} (s : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "r" => (contentLocalComplementSet s a).card
local notation "e" => contentLocalProductAxes s a ha
local notation "s₂" => s ∘ (contentLocalProductAxes s a ha).symm ∘ Sum.inr
local notation "S" => originalRotationLeviLie r (s₂)
local notation "J" => contentLeviProductLieEquiv s (e) (contentLocalProductAxes_abs_disjoint s a ha)
local notation "j" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n s)
local notation "E" => splitLevelProduct s a ha
local notation "ι" => fun i : Fin m ↦ (e).symm (.inl i)
local notation "ε" => fun i : Fin m ↦ (compactFactorSigns p q i : ℂ)
local notation "f" => contentLocalNativeFactorSection s a ha
local notation "H" => originalNativeFullCartanParameter n

variable (τ : originalNativeCompactCartan n →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ
    (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n s))
  (hτ : ∀ z : originalNativeCompactCartan n,
    ((originalGradedLeviPair n s).inclusion (τ z)).val = z.val.val)
local notation "χ" => originalGradedCommonDeterminantCharacter n s
local notation "b" => ((n+1 : ℕ) : ℂ)
local notation "s₁" => s ∘ (e).symm ∘ Sum.inl
local notation "L" => originalRotationLeviLie m (s₁)
local notation "M" => contentLocalNativeFactorLieEquiv s a ha

include τ hτ in
theorem split_determinant_unit (i : Fin m) :
    (χ).differential ((f) (single i i 1)) = (b) := by
  have h := originalGradedCommonDeterminantWeight_coordinates n s τ hτ ((ι) i)
  change (χ).differential ((originalGradedLeviPair n s).inclusion
    (τ (originalNativeCompactCartanBasis n ((ι) i)))) =
      (b) * (gradingSign (s ((ι) i)) : ℂ) at h
  have he : (originalGradedLeviPair n s).inclusion (τ (originalNativeCompactCartanBasis n ((ι) i))) =
      (j) ((H) (Pi.single ((ι) i) 1)) :=
    Subtype.ext ((hτ _).trans (originalNativeCompactCartanBasis_original_element n ((ι) i)))
  have hε : (ε) i * (ε) i = 1 := by
    rw [← Complex.ofReal_mul,compactFactorSigns_square,Complex.ofReal_one]
  rw [he,split_factor_axis,map_smul,smul_eq_mul,split_factor_axis_sign] at h
  have hn : (ε) i ≠ 0 := fun h₀ ↦ zero_ne_one ((zero_mul _).symm.trans
    ((congrArg (fun z ↦ z * (ε) i) h₀.symm).trans hε))
  exact mul_left_cancel₀ hn (h.trans (mul_comm _ _))

include τ hτ in
theorem split_determinant_trace (x : L) :
    (χ).differential ((J) (x,0)) = (b) * ((M) x).trace := by
  have h := matrix_character_trace ((χ).differential.comp (f)) (b)
    (split_determinant_unit s a ha τ hτ) ((M) x)
  change (χ).differential ((J) ((M).symm ((M) x),0)) = _ at h
  rwa [LieEquiv.symm_apply_apply] at h

end ClassicalFPP.SectionFour
