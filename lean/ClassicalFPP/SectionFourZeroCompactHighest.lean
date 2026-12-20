import ClassicalFPP.SectionFourZeroLeviPair
import ClassicalFPP.SectionFourOriginalHighestNativeCriterion
import ClassicalFPP.CorestrictionTensor
import ClassicalFPP.SectionFourCorestrictCompactHighest

/-! The same highest vectors on the zero-content compact factor. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
variable (n : ℕ)
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (0 : Fin n → ℝ)
local notation "φ" => compactConstantLevelOriginalEquiv n 0

/-- The zero-factor tangent matrix is the original compact tangent
matrix under the actual coordinate equivalence. -/
theorem originalZeroCompact_nativeTangent (T : (P).k) :
    originalLeviNativeTangentMatrix n (0 : Fin n → ℝ)
      (coordinateTangentMap (φ).symm.toBialgHom (originalCompactTangentEquiv n T)) =
      originalNativeCompactLieEquiv n T := by
  apply originalLeviNativeTangentMatrix_of_compact n (0 : Fin n → ℝ) _ T
  change originalZeroLeviLieEquiv n ((originalGradedLeviPair n (0 : Fin n → ℝ)).inclusion
    (coordinateTangentMap (φ).symm.toBialgHom (originalCompactTangentEquiv n T))) = T.val
  rw [← originalZeroLeviPair_inverse_inclusion, (originalZeroLeviLieEquiv n).apply_symm_apply]
  exact originalCompactTangentEquiv_inclusion n T

/-- Compact types on the zero factor are transported along the actual
original compact Hopf equivalence. -/
abbrev originalZeroCompactType (σ : CompactType (compactLeviCoordinateAlgebra n (0 : Fin n → ℝ))) :
    CompactType (compactSymplecticCoordinateAlgebra n) :=
  corestrictCompactType (φ).symm.toBialgHom.toCoalgHom (φ).symm.injective σ

set_option backward.isDefEq.respectTransparency.types false

/-- A prescribed zero-factor highest vector remains the identical
highest vector for the original lower-rank symplectic compact group. -/
theorem originalZeroCompact_highest_of_native
    (σ : CompactType (compactLeviCoordinateAlgebra n (0 : Fin n → ℝ)))
    (α : Fin n → ℂ) (v : Fin σ.dim → ℂ)
    (hv : OriginalNativeMatrixHighestVector (0 : Fin n → ℝ) σ.action α v) :
    (D).IsHighestWeight (originalZeroCompactType n σ) (originalNativeCompactWeight n α) := by
  exact originalCompactType_highest_of_corestrict n (φ).symm.toBialgHom (φ).symm.injective
    (originalLeviNativeTangentMatrix n (0 : Fin n → ℝ)) (originalZeroCompact_nativeTangent n)
    σ α v hv.1 hv.2.1 hv.2.2

set_option backward.isDefEq.respectTransparency.types true

/-- Conversely, every specified original compact highest vector gives
the native highest equations on the actual zero factor. -/
theorem originalZeroCompact_native_of_highest
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (ξ : Module.Dual ℂ (originalNativeCompactCartan n))
    (hξ : (D).IsHighestWeight δ ξ) :
    ∃ v : Fin δ.dim → ℂ,
      OriginalNativeMatrixHighestVector (0 : Fin n → ℝ)
        (corestrictRationalComodule (φ).toBialgHom.toCoalgHom δ.action)
        (originalNativeCompactWeightCoordinates n ξ) v := by
  obtain ⟨v, hv, hcart, hpos⟩ := hξ
  letI := δ.action
  have hOp (Y : AlgebraicGroupLieAlgebra ℂ B) :
      (letI := corestrictRationalComodule (φ).toBialgHom.toCoalgHom δ.action;
        coactComponent (tangentFunctional B Y) v) =
      coactComponent (tangentFunctional A (originalCompactTangentEquiv n
        (originalLeviCompactTangent n (0 : Fin n → ℝ) Y))) v := by
    rw [corestrict_coactComponent]
    have he : originalCompactTangentEquiv n (originalLeviCompactTangent n (0 : Fin n → ℝ) Y) =
        coordinateTangentMap (φ).toBialgHom Y := by
      change originalCompactTangentEquiv n ((originalCompactTangentEquiv n).symm
        (coordinateTangentMap (compactLeviComplexRestriction n (0 : Fin n → ℝ)) Y)) = _
      rw [(originalCompactTangentEquiv n).apply_symm_apply,
        compactConstantLevelOriginalEquiv_restriction]
      rfl
    rw [he]
    exact congrArg (fun ℓ : A →ₗ[ℂ] ℂ ↦ coactComponent ℓ v)
      (coordinateTangentMap_functional (φ).toBialgHom Y).symm
  have hm (Y : AlgebraicGroupLieAlgebra ℂ B) :
      originalNativeCompactLieEquiv n (originalLeviCompactTangent n (0 : Fin n → ℝ) Y) =
        originalLeviNativeTangentMatrix n (0 : Fin n → ℝ) Y :=
    (originalLeviNativeTangentMatrix_of_compact n (0 : Fin n → ℝ) Y _
      (originalLeviCompactTangent_inclusion n (0 : Fin n → ℝ) Y)).symm
  refine ⟨v, hv, ?_, ?_⟩
  · intro Y a ha
    let T : originalNativeCompactCartan n :=
      ⟨originalLeviCompactTangent n (0 : Fin n → ℝ) Y, by
        change (originalNativeCompactLieEquiv n _).IsDiag
        rw [hm Y, ha]
        exact Matrix.isDiag_diagonal a⟩
    have hc : originalNativeCompactCartanCoordinates n T = a := by
      change (originalNativeCompactLieEquiv n _).diag = a
      rw [hm Y, ha, Matrix.diag_diagonal]
    rw [hOp]
    have he := hcart T
    change coactComponent (tangentFunctional A (originalCompactTangentEquiv n T.val)) v = ξ T • v at he
    have hw := originalNativeCompactWeight_eval_coordinates n ξ T
    rw [hc] at hw
    exact he.trans (congrArg (fun z : ℂ ↦ z • v) hw)
  · intro Y hY
    rw [hOp]
    have hy := originalNativeCompact_positive_of_strictUpper n
      (originalLeviCompactTangent n (0 : Fin n → ℝ) Y) (by rw [hm Y]; exact hY)
    exact hpos ⟨_, hy⟩

end ClassicalFPP.SectionFour
