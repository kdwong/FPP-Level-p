import ClassicalFPP.RealMatrixContragredient
import ClassicalFPP.SectionFourPlaneOriginalCovariance

/-! The opposite normalized action obtained from the original inverse-transpose involution. -/

noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Iₘ" => 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
local notation "Iₚ" => 𝓘(ℝ, planeRealParabolicAlgebra)
local notation "𝔤" => GroupLieAlgebra Iₘ (Matrix.GeneralLinearGroup (Fin 3) ℝ)
local notation "𝔭" => GroupLieAlgebra Iₚ planeRealParabolicGroup
local notation "Θ" => complexificationLieHom (LieGroups.homLieHom
  (generalLinearInverseTranspose (n := 3)).toMonoidHom generalLinearInverseTranspose_smooth)

variable {D S : Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup S] [Module ℂ S]

/-- The opposite normalized differential is the original one with the
plane action twisted by negative transpose and the two exponents negated. -/
theorem normalizedOppositePlaneInducingAction_transport
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D) (x t : ℂ) :
    normalizedOppositePlaneInducingAction σ x t =
      (normalizedPlaneInducingAction (σ.comp (negativeTransposeLieEquiv 2).toLieHom) (-x) (-t)).comp
        oppositeToOriginal := by
  apply LieHom.ext
  intro X
  apply LinearMap.ext
  intro d
  change σ (oppositePlaneBlock X) d +
      (t * (-planeDeterminantCharacter (oppositeToOriginal X)) +
        x * (-planeLine (oppositeToOriginal X)) +
          parabolicHalfTrace planeNilradicalAdjoint (oppositeToOriginal X)) • d =
    σ (oppositePlaneBlock X) d +
      ((-t) * planeDeterminantCharacter (oppositeToOriginal X) +
        (-x) * planeLine (oppositeToOriginal X) +
          parabolicHalfTrace planeNilradicalAdjoint (oppositeToOriginal X)) • d
  module

/-- Pullback of the actual general linear tangent action through the
differential of the original inverse-transpose group involution. -/
def planeContragredientAction (Γ : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ S) :
    (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ S := Γ.comp Θ

theorem planeContragredientAction_matrix
    (Γ : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ S) (X : Mat) :
    planeOriginalMatrixAction (planeContragredientAction Γ) X =
      planeOriginalMatrixAction Γ (negativeTransposeLieEquiv 3 X) := by
  have hi : Θ ((generalLinearMatrixLieEquiv (I := Fin 3)).symm X) =
      (generalLinearMatrixLieEquiv (I := Fin 3)).symm (negativeTransposeLieEquiv 3 X) := by
    apply (generalLinearMatrixLieEquiv (I := Fin 3)).injective
    simp only [LieEquiv.coe_toLieHom]
    rw [generalLinearInverseTranspose_complexified, LieEquiv.apply_symm_apply,
      LieEquiv.apply_symm_apply]
    rfl
  change Γ (Θ ((generalLinearMatrixLieEquiv (I := Fin 3)).symm X)) = _
  rw [hi]
  rfl

/-- Inverse transpose fixes the original orthogonal compact group pointwise. -/
theorem generalLinearInverseTranspose_compact (g : planeCompactGroup) :
    generalLinearInverseTranspose (planeCompactGeneralLinear g) = planeCompactGeneralLinear g := by
  apply Units.ext
  change (g.val.transpose).transpose = g.val
  exact Matrix.transpose_transpose g.val

theorem planeContragredientAction_compact
    (Γ : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ S) (X : compactLie) :
    planeOriginalMatrixAction (planeContragredientAction Γ) X.val =
      planeOriginalMatrixAction Γ X.val := by
  have hX := (LieAlgebra.Orthogonal.mem_so (Fin 3) ℂ X.val).mp X.property
  rw [planeContragredientAction_matrix, negativeTransposeLieEquiv_apply, hX, neg_neg]

theorem planeContragredientMap_adjoint (g : planeCompactGroup) (Z : ℂ ⊗[ℝ] 𝔤) :
    Θ (complexifiedGroupAdjoint (I := Iₘ) planeCompactGeneralLinear g Z) =
      complexifiedGroupAdjoint (I := Iₘ) planeCompactGeneralLinear g (Θ Z) := by
  apply (generalLinearMatrixLieEquiv (I := Fin 3)).injective
  simp only [LieEquiv.coe_toLieHom]
  rw [generalLinearInverseTranspose_complexified, planeCompactGeneralLinear_complexifiedAdjoint,
    planeCompactGeneralLinear_complexifiedAdjoint, generalLinearInverseTranspose_complexified]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc]

/-- Compact covariance is retained on the same original compact representation. -/
theorem planeContragredientAction_covariant
    (Γ : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ S)
    (π : Representation ℂ planeCompactGroup S)
    (hΓ : ∀ (g : planeCompactGroup) (Z : ℂ ⊗[ℝ] 𝔤) (s : S),
      π g (Γ Z s) =
        Γ (complexifiedGroupAdjoint (I := Iₘ) planeCompactGeneralLinear g Z) (π g s))
    (g : planeCompactGroup) (Z : ℂ ⊗[ℝ] 𝔤) (s : S) :
    π g (planeContragredientAction Γ Z s) =
      planeContragredientAction Γ
        (complexifiedGroupAdjoint (I := Iₘ) planeCompactGeneralLinear g Z) (π g s) := by
  change π g (Γ (Θ Z) s) =
    Γ (Θ (complexifiedGroupAdjoint (I := Iₘ) planeCompactGeneralLinear g Z)) (π g s)
  rw [hΓ, planeContragredientMap_adjoint]

/-- Original normalized parabolic evaluation for the twisted plane
module implies the required opposite-parabolic evaluation on the same space. -/
theorem planeOriginalMatrixAction_opposite_evaluation
    (Γ : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ S) (ε : S →ₗ[ℂ] D)
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D) (x t : ℂ)
    (hΓ : ∀ (X : 𝔭) (s : S),
      ε (Γ (1 ⊗ₜ[ℝ]
        LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ) planeRealParabolicGroup.subtype X) s) =
          planeOriginalInducingAction (σ.comp (negativeTransposeLieEquiv 2).toLieHom) (-x) (-t)
            (1 ⊗ₜ[ℝ] X) (ε s))
    (X : oppositePlaneParabolic) (s : S) :
    ε (planeOriginalMatrixAction (planeContragredientAction Γ) X.val s) =
      normalizedOppositePlaneInducingAction σ x t X (ε s) := by
  rw [planeContragredientAction_matrix]
  change ε (planeOriginalMatrixAction Γ (oppositeToOriginal X).val s) = _
  rw [planeOriginalMatrixAction_evaluation Γ ε
    (σ.comp (negativeTransposeLieEquiv 2).toLieHom) (-x) (-t) hΓ,
    normalizedOppositePlaneInducingAction_transport]
  rfl

end ClassicalFPP.SectionFour.RealPlane
