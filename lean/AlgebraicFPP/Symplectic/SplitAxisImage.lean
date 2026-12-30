import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitLevelProduct
import ClassicalFPP.SectionFourGradedCommonCharacter

/-! Image of a single diagonal coordinate under the native
first-factor section of the original graded Levi. -/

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


private theorem zero_axis_grade (k : ℕ) : originalNativeParameterElement k 0 = 0 := by
  have h : (⟨originalNativeParameterElement k 0,originalNativeParameterElement_mem_fullCartan k 0⟩ :
      originalNativeFullCartan k) = 0 := by
    apply (originalNativeFullCartanCoordinates k).injective
    rw [originalNativeFullCartanCoordinates_parameter,map_zero]
    funext i
    simp
  exact congrArg Subtype.val h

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

theorem split_factor_axis (i : Fin m) :
    (j) ((H) (Pi.single ((ι) i) 1)) = (ε) i • (f) (single i i 1) := by
  change (j) ((H) (Pi.single ((ι) i) 1)) =
    (ε) i • (E) (single i i 1,0)
  apply (show Function.Injective (E).symm from (E).symm.injective)
  rw [map_smul,LieEquiv.symm_apply_apply]
  apply Prod.ext
  · rw [splitLevelProduct_first]
    change _ = (ε) i • single i i (1 : ℂ)
    rw [smul_single,smul_eq_mul,mul_one,← diagonal_single]
    apply congrArg Matrix.diagonal
    funext k
    by_cases hk : k = i
    · subst k
      simp
    have hx : (ι) k ≠ (ι) i := fun h ↦ hk (Sum.inl.inj ((e).symm.injective h))
    simp [Pi.single_apply,hk,Ne.symm hk,hx,Ne.symm hx]
  · change _ = (ε) i • (0 : S)
    rw [smul_zero]
    apply Subtype.ext
    rw [splitLevelProduct_second]
    have he : (Pi.single ((ι) i) (1 : ℝ)) ∘ (e).symm ∘ Sum.inr = 0 := by
      funext k
      have h : (e).symm (.inr k) ≠ (ι) i := fun w ↦ Sum.inr_ne_inl ((e).symm.injective w)
      simp [Pi.single_apply,h,Ne.symm h]
    rw [he]
    exact zero_axis_grade r

theorem split_factor_axis_sign (i : Fin m) :
    (gradingSign (s ((ι) i)) : ℂ) = (ε) i := by
  have h : s ((ι) i) = compactFactorSignedLevel p q a i :=
    congrFun (contentLocalProductAxes_factor_grading s a ha) i
  rw [h]
  cases hi : finSumFinEquiv.symm i <;>
    simp [compactFactorSigns,compactFactorSignedLevel,hi,gradingSign_of_pos ha,
      gradingSign_of_neg (neg_neg_of_pos ha)]

end ClassicalFPP.SectionFour
