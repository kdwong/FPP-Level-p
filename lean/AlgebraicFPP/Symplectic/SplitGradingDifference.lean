import AlgebraicFPP.Symplectic.SplitRetainedRow
import AlgebraicFPP.Symplectic.SplitLeviCoordinates
import ClassicalFPP.SectionFourOriginalProductFullCartan

/-! The difference of two gradings agreeing on all the exterior axes. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained

variable {n : ℕ} (c : Fin n → ℝ)
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "e" => zeroFirstProductAxes c
local notation "c₀" => c ∘ (e).symm ∘ Sum.inl
local notation "c₁" => c ∘ (e).symm ∘ Sum.inr
local notation "E" => zeroFactorProductLieEquiv c
local notation "j" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)
local notation "j₀" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi r (c₀))
local notation "j₁" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi k (c₁))
local notation "Z" => zeroGradeLieEquiv (c₀) (zeroFirstProductAxes_zero_grading c)
local notation "a" => contentLevelIndex c 0

private theorem zero_grading (m : ℕ) : originalNativeFullCartanParameter m 0 = 0 := by
  apply (originalNativeFullCartanCoordinates m).injective
  rw [originalNativeFullCartanCoordinates_parameter, map_zero]
  ext i
  simp

/-- If the finer grading is unchanged off the zero block, its
difference from the coarser grading is the embedded inner grading. -/
theorem grading_difference (d : Fin n → ℝ) (w : Fin r → ℝ)
    (hout : ∀ i, c i ≠ 0 → d i = c i) (hin : ∀ i, d ((a) i) = w i) :
    ((E) ((originalNativeFullCartanParameter r w).val,0)).val =
      (originalNativeFullCartanParameter n d).val - (originalNativeFullCartanParameter n c).val := by
  have h₀ : d ∘ (e).symm ∘ Sum.inl = w := by
    funext i
    rw [Function.comp_apply, Function.comp_apply, zeroFirstProductAxes_zero]
    exact hin i
  have h₁ : d ∘ (e).symm ∘ Sum.inr = (c₁) :=
    funext fun i ↦ hout _ (zeroContentProductAxes_nonzero c i)
  suffices h : (E) ((originalNativeFullCartanParameter r w).val,0) =
      (j) (originalNativeFullCartanParameter n d) - (j) (originalNativeFullCartanParameter n c)
    from congrArg Subtype.val h
  rw [← contentLeviProductLieJoin_parameter c (e) d,
    ← contentLeviProductLieJoin_parameter c (e) c, ← map_sub]
  change contentLeviProductLieJoin c (e) ((Z) (originalNativeFullCartanParameter r w).val,0) = _
  apply congrArg (contentLeviProductLieJoin c (e))
  apply Prod.ext
  · change (Z) (originalNativeFullCartanParameter r w).val =
      (j₀) (originalNativeFullCartanParameter r (d ∘ (e).symm ∘ Sum.inl)) -
        (j₀) (originalNativeFullCartanParameter r (c₀))
    have hz : originalNativeFullCartanParameter r (c₀) = 0 := by
      rw [zeroFirstProductAxes_zero_grading c, zero_grading]
    rw [h₀, hz, map_zero, sub_zero]
    apply Subtype.ext
    exact zeroGradeLieEquiv_val (c₀) (zeroFirstProductAxes_zero_grading c) _
  · change 0 = (j₁) (originalNativeFullCartanParameter k (d ∘ (e).symm ∘ Sum.inr)) -
      (j₁) (originalNativeFullCartanParameter k (c₁))
    rw [h₁, sub_self]

end Retained

end ClassicalFPP.SectionFour
