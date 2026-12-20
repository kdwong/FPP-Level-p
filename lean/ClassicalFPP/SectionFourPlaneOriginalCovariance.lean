import ClassicalFPP.SectionFourPlaneOriginalSource
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjoint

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
  have hm (A B : MR) : realMatrixLieInclusion (A * B) =
      realMatrixLieInclusion A * realMatrixLieInclusion B :=
    map_mul ((Algebra.ofId ℝ ℂ).mapMatrix) A B
  have hg : realMatrixLieInclusion (planeCompactGeneralLinear g).val = planeCompactMatrix g := rfl
  have hi : realMatrixLieInclusion ((planeCompactGeneralLinear g)⁻¹).val =
      (planeCompactMatrix g).transpose := by ext i j; rfl
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add Z Z' hZ hZ' => simp only [map_add, Matrix.mul_add, Matrix.add_mul, hZ, hZ']
  | tmul z X =>
    rw [complexifiedGroupAdjoint_tmul, generalLinearMatrixLieEquiv_tmul,
      unitsLieAlgebraEquiv_lieAdjoint, generalLinearMatrixLieEquiv_tmul, hm, hm, hg, hi]
    simp only [Matrix.mul_smul, Matrix.smul_mul]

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
