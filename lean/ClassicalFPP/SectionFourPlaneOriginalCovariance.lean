import ClassicalFPP.SectionFourPlaneOriginalSource
import ClassicalFPP.RealMatrixAdjoint

/-! Compact covariance in the original defining matrix coordinates. -/

noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "MR" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Iₘ" => 𝓘(ℝ, MR)
local notation "𝔤" => GroupLieAlgebra Iₘ (Matrix.GeneralLinearGroup (Fin 3) ℝ)

/-- The original complexified adjoint action is conjugation by the
defining orthogonal matrix in the fixed complex matrix coordinates. -/
theorem planeCompactGeneralLinear_complexifiedAdjoint
    (g : planeCompactGroup) (Z : ℂ ⊗[ℝ] 𝔤) :
    generalLinearMatrixLieEquiv
        (complexifiedGroupAdjoint (I := Iₘ) planeCompactGeneralLinear g Z) =
      planeCompactMatrix g * generalLinearMatrixLieEquiv Z * (planeCompactMatrix g).transpose := by
  rw [generalLinearMatrixLieEquiv_complexifiedAdjoint]
  rfl

variable {S : Type*} [AddCommGroup S] [Module ℂ S]

/-- Compact covariance of an actual induced action implies compact
covariance of its matrix-coordinate action on traceless symmetric directions. -/
theorem planeOriginalMatrixAction_covariant
    (Γ : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ S)
    (π : Representation ℂ planeCompactGroup S)
    (hΓ : ∀ (g : planeCompactGroup) (Z : ℂ ⊗[ℝ] 𝔤) (s : S),
      π g (Γ Z s) =
        Γ (complexifiedGroupAdjoint (I := Iₘ) planeCompactGeneralLinear g Z) (π g s))
    (g : planeCompactGroup) (Y : symmetricTracefree) (s : S) :
    π g (planeOriginalMatrixAction Γ Y.val s) =
      planeOriginalMatrixAction Γ (planeSourceRepresentation g Y).val (π g s) := by
  have hi : complexifiedGroupAdjoint (I := Iₘ) planeCompactGeneralLinear g
      ((generalLinearMatrixLieEquiv (I := Fin 3)).symm Y.val) =
        (generalLinearMatrixLieEquiv (I := Fin 3)).symm (planeSourceRepresentation g Y).val := by
    apply (generalLinearMatrixLieEquiv (I := Fin 3)).injective
    simp only [LieEquiv.coe_toLieHom]
    rw [planeCompactGeneralLinear_complexifiedAdjoint, LieEquiv.apply_symm_apply,
      LieEquiv.apply_symm_apply]
    rfl
  change π g (Γ ((generalLinearMatrixLieEquiv (I := Fin 3)).symm Y.val) s) =
    Γ ((generalLinearMatrixLieEquiv (I := Fin 3)).symm (planeSourceRepresentation g Y).val) (π g s)
  rw [hΓ, hi]

end ClassicalFPP.SectionFour.RealPlane
