import AlgebraicFPP.Symplectic.SplitRowAxis
import AlgebraicFPP.Symplectic.SplitAxisImage
import ClassicalFPP.SectionFourOriginalRealWeights

/-! The signed compact diagonal is the image of the corresponding matrix unit. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1660000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


namespace LevelRefinement

variable {n : ℕ} (s : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "e" => contentLocalProductAxes s a ha
local notation "ι" => fun i : Fin m ↦ (e).symm (.inl i)

theorem splitRowAxis_image (i : Fin m) :
    ((splitRowAxis s a ha i).val.val) =
      (contentLocalNativeFactorSection s a ha (single i i 1)).val := by
  let ε := (compactFactorSigns p q i : ℂ)
  have hε : ε * ε = 1 := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_one] using
      congrArg Complex.ofReal (compactFactorSigns_square p q i)
  have h := congrArg (fun z : originalGradedLevi n s ↦ z.val) (split_factor_axis s a ha i)
  change originalNativeParameterElement n (Pi.single ((ι) i) 1) =
    ε • (contentLocalNativeFactorSection s a ha (single i i 1)).val at h
  change ε • (originalNativeCompactCartanBasis n ((ι) i)).val.val = _
  rw [originalNativeCompactCartanBasis_original_element,h,smul_smul,hε,one_smul]

end LevelRefinement
end ClassicalFPP.SectionFour
