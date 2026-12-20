import ClassicalFPP.SectionFourPlaneOriginalCompact
import ClassicalFPP.SectionFourPlaneOriginalTransition

/-! Differentiation of the original source compact intertwiner. -/

noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance sourceReal (U : Type*) [AddCommGroup U] [Module ℂ U] : Module ℝ U :=
  Module.restrictScalars ℝ ℂ U

private local instance sourceTower (U : Type*) [AddCommGroup U] [Module ℂ U] :
    IsScalarTower ℝ ℂ U := IsScalarTower.restrictScalars ℝ ℂ U

local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "Iₘ" => 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
local notation "𝔨" => GroupLieAlgebra Iₖ planeCompactGroup
local notation "𝔤" => GroupLieAlgebra Iₘ (Matrix.GeneralLinearGroup (Fin 3) ℝ)

variable {W S : Type*} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  [AddCommGroup S] [Module ℂ S]

/-- An original compact intertwiner intertwines the matrix-coordinate
compact Lie actions whenever the ambient action restricts to the actual
orbit differential of the compact induced representation. -/
theorem planeOriginalMatrixAction_source
    (Γ : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ S)
    (π : Representation ℂ planeCompactGroup S) (hπ : IsSmoothLocallyFinite (I := Iₖ) π)
    (τ : Representation ℂ planeCompactGroup W)
    (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
    (T : τ.IntertwiningMap π)
    (hΓ : ∀ X : 𝔨,
      Γ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) planeCompactGeneralLinear X) =
        smoothLocallyFiniteDifferential hπ X)
    (Y : compactLie) (w : W) :
    planeOriginalMatrixAction Γ Y.val (T w) = T (planeCompactDifferential τ hτ Y w) := by
  let dK := LieGroups.homLieHom planeCompactGeneralLinear planeCompactGeneralLinear_smooth
  have hall (Z : ℂ ⊗[ℝ] 𝔨) :
      Γ (complexificationLieHom dK Z) (T w) =
        T (complexifiedFiniteRepresentationLieHom inferInstance τ hτ Z w) := by
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | add Z Z' hZ hZ' => simp only [map_add, LinearMap.add_apply, hZ, hZ']
    | tmul z X =>
      rw [complexifiedFiniteRepresentationLieHom_apply,
        complexifiedFiniteRepresentationDifferential_tmul]
      change Γ (z ⊗ₜ[ℝ]
        LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) planeCompactGeneralLinear X) (T w) =
          T (z • finiteRepresentationDifferential inferInstance τ hτ X w)
      have hz : z ⊗ₜ[ℝ] LieGroups.homLieDifferential
          (I := Iₖ) (J := Iₘ) planeCompactGeneralLinear X =
            z • ((1 : ℂ) ⊗ₜ[ℝ] LieGroups.homLieDifferential
              (I := Iₖ) (J := Iₘ) planeCompactGeneralLinear X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hz, map_smul, LinearMap.smul_apply, hΓ, map_smul]
      exact congrArg (fun s : S ↦ z • s)
        (smoothLocallyFiniteDifferential_natural_of_finite inferInstance hτ hπ T X w).symm
  obtain ⟨Z, rfl⟩ := planeCompactLieEquiv.surjective Y
  have hi : (generalLinearMatrixLieEquiv (I := Fin 3)).symm (planeCompactLieEquiv Z).val =
      complexificationLieHom dK Z := by
    apply (generalLinearMatrixLieEquiv (I := Fin 3)).injective
    simp only [LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply]
    exact (DFunLike.congr_fun planeCompactGeneralLinear_complexified Z).symm
  change Γ ((generalLinearMatrixLieEquiv (I := Fin 3)).symm (planeCompactLieEquiv Z).val) (T w) =
    T (complexifiedFiniteRepresentationLieHom inferInstance τ hτ
      (planeCompactLieEquiv.symm (planeCompactLieEquiv Z)) w)
  rw [hi, LieEquiv.symm_apply_apply]
  exact hall Z

end ClassicalFPP.SectionFour.RealPlane
