import ClassicalFPP.SectionFourOriginalNativeOrderedProjection
import ClassicalFPP.SectionFourOriginalProductCartanLie
import ClassicalFPP.SectionFourOriginalProductFullCartan
import ClassicalFPP.SectionFourOriginalNativeProductFactor

/-! The original Levi algebra, with a single signed level expressed
in native matrix coordinates and the complement unchanged. -/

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


open private productLieEquiv from ClassicalFPP.SectionFourOriginalNativeOrderedProjection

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

/-- The unsorted native matrix factor with the complementary Levi. -/
def splitLevelProduct : (Matrix (Fin m) (Fin m) ℂ × (S)) ≃ₗ⁅ℂ⁆ originalGradedLevi n s :=
  (productLieEquiv (contentLocalNativeFactorLieEquiv s a ha).symm
    (LieEquiv.refl : (S) ≃ₗ⁅ℂ⁆ (S))).trans (J)

local notation "E" => splitLevelProduct s a ha

theorem splitLevelProduct_first (t : Fin n → ℝ) :
    ((E).symm ((j) (originalNativeFullCartanParameter n t))).1 =
      diagonal (fun i ↦ ((compactFactorSigns p q i * t ((e).symm (.inl i)) : ℝ) : ℂ)) := by
  change contentLocalNativeFactorProjection s a ha
    ((j) (originalNativeFullCartanParameter n t)) = _
  rw [contentLocalNativeFactorProjection_fullCartan,
    originalNativeFullCartanCoordinates_parameter]
  simp only [Complex.ofReal_mul]

theorem splitLevelProduct_second (t : Fin n → ℝ) :
    ((E).symm ((j) (originalNativeFullCartanParameter n t))).2.val =
      originalNativeParameterElement r (t ∘ (e).symm ∘ Sum.inr) := by
  change ((J).symm ((j) (originalNativeFullCartanParameter n t))).2.val = _
  rw [contentLeviProductLieEquiv_cartan]
  change (originalFullCartanRestriction (fun i : Fin r ↦ (e).symm (.inr i))
    (originalNativeFullCartanParameter n t)).val = _
  rw [originalFullCartanRestriction_parameter]
  rfl

end ClassicalFPP.SectionFour
