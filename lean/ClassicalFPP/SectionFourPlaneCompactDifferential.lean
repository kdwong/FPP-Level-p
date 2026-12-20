import ClassicalFPP.SectionFourPlaneCompactSource
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalCayleyChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential

/-! Smoothness and the actual orbit differential of the original compact matrix action. -/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley RightActions

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance] LieRing.ofAssociativeRing

abbrev planeCompactRealModel :=
  ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (Fin 3) ℝ))

local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "Mℝ" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Iₘ" => 𝓘(ℝ, Mat)

private local instance compactMatrixSmoothMul : ContMDiffMul Iₘ ∞ Mat := ⟨by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contDiff_mul.contMDiff⟩

private local instance sourceDifferentialReal : Module ℝ symmetricTracefree :=
  Module.restrictScalars ℝ ℂ symmetricTracefree

private local instance sourceDifferentialTower : IsScalarTower ℝ ℂ symmetricTracefree :=
  IsScalarTower.restrictScalars ℝ ℂ symmetricTracefree

def planeComplexificationCLM : Mℝ →L[ℝ] Mat :=
  Complex.ofRealCLM.toLinearMap.mapMatrix.toContinuousLinearMap

@[simp] theorem planeComplexificationCLM_apply (X : Mℝ) (a b : Fin 3) :
    planeComplexificationCLM X a b = (X a b : ℂ) := rfl

theorem planeComplexificationCLM_transpose (X : Mℝ) :
    planeComplexificationCLM X.transpose = (planeComplexificationCLM X).transpose := rfl

def planeTransposeCLM : Mat →L[ℝ] Mat :=
  (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℂ).toLinearMap.toContinuousLinearMap

@[simp] theorem planeTransposeCLM_apply (X : Mat) : planeTransposeCLM X = X.transpose := rfl

theorem planeCompactMatrix_smooth : ContMDiff Iₖ Iₘ ∞ planeCompactMatrix := by
  change ContMDiff Iₖ Iₘ ∞ (planeComplexificationCLM ∘ (fun g : planeCompactGroup ↦ g.val))
  exact planeComplexificationCLM.contMDiff.comp (contMDiff_specialOrthogonalCayley_coe (J := Fin 3))

theorem planeMatrixRepresentation_smooth :
    IsSmoothFiniteRepresentation (I := Iₖ) inferInstance planeMatrixRepresentation := by
  apply (isSmoothFiniteRepresentation_iff_contMDiff inferInstance planeMatrixRepresentation
    (LinearEquiv.refl ℂ Mat)).mpr
  intro Y
  change ContMDiff Iₖ Iₘ ∞
    (fun g : planeCompactGroup ↦ planeCompactMatrix g * Y * (planeCompactMatrix g).transpose)
  exact (planeCompactMatrix_smooth.mul contMDiff_const).mul
    (planeTransposeCLM.contMDiff.comp planeCompactMatrix_smooth)

theorem planeSourceRepresentation_smooth :
    IsSmoothFiniteRepresentation (I := Iₖ) inferInstance planeSourceRepresentation := by
  apply isSmoothFiniteRepresentation_of_injective_intertwining inferInstance inferInstance
    planeMatrixRepresentation planeSourceRepresentation planeMatrixRepresentation_smooth
    symmetricTracefree.subtype Subtype.val_injective
  exact planeSource_inclusion_intertwines

theorem planeCompactMatrix_mfderiv :
    mfderiv Iₖ Iₘ planeCompactMatrix (1 : planeCompactGroup) =
      planeComplexificationCLM.comp
        ((2 : ℝ) • (LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (Fin 3) ℝ)).subtypeL) := by
  change mfderiv Iₖ Iₘ (planeComplexificationCLM ∘ (fun g : planeCompactGroup ↦ g.val)) 1 = _
  rw [mfderiv_comp (1 : planeCompactGroup)
    planeComplexificationCLM.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    ((contMDiff_specialOrthogonalCayley_coe (J := Fin 3)).mdifferentiableAt (by simp)),
    planeComplexificationCLM.hasFDerivAt.hasMFDerivAt.mfderiv,
    mfderiv_specialOrthogonalCayley_coe_one]

def planeMatrixVelocity (X : GroupLieAlgebra Iₖ planeCompactGroup) : Mat :=
  planeComplexificationCLM ((2 : ℝ) • (show planeCompactRealModel from X).val)

theorem planeMatrixRepresentation_differential
    (X : GroupLieAlgebra Iₖ planeCompactGroup) (Y : Mat) :
    finiteRepresentationDifferential inferInstance planeMatrixRepresentation
        planeMatrixRepresentation_smooth X Y =
      planeMatrixVelocity X * Y + Y * (planeMatrixVelocity X).transpose := by
  have he := finiteOrbitDerivative_map inferInstance planeMatrixRepresentation
    (LinearEquiv.refl ℂ Mat) planeMatrixRepresentation_smooth Y X
  change finiteRepresentationDifferential inferInstance planeMatrixRepresentation
      planeMatrixRepresentation_smooth X Y =
    mfderiv Iₖ Iₘ (fun g : planeCompactGroup ↦
      planeCompactMatrix g * Y * (planeCompactMatrix g).transpose) 1 X at he
  rw [he]
  have hG := planeCompactMatrix_smooth.mdifferentiableAt (x := (1 : planeCompactGroup)) (by simp)
  have hT := planeTransposeCLM.hasFDerivAt.hasMFDerivAt.comp (1 : planeCompactGroup) hG.hasMFDerivAt
  have hC : HasMFDerivAt Iₖ Iₘ (fun _ : planeCompactGroup ↦ Y) 1 0 := hasMFDerivAt_const _ _
  have hp := (hG.hasMFDerivAt.mul' hC).mul' hT
  have hv := congrArg (fun L : GroupLieAlgebra Iₖ planeCompactGroup →L[ℝ] Mat ↦ L X) hp.mfderiv
  let dG : Mat := (mfderiv Iₖ Iₘ planeCompactMatrix 1) X
  have hdG : dG = planeMatrixVelocity X := by
    dsimp only [dG]
    rw [planeCompactMatrix_mfderiv]
    rfl
  change (mfderiv Iₖ Iₘ (fun g : planeCompactGroup ↦
      planeCompactMatrix g * Y * (planeCompactMatrix g).transpose) 1) X =
    (planeCompactMatrix 1 * Y) * dG.transpose +
      (planeCompactMatrix 1 * 0 + dG * Y) * (planeCompactMatrix 1).transpose at hv
  rw [hdG] at hv
  simpa only [map_one, Matrix.transpose_one, mul_zero, zero_add, mul_one, one_mul,
    add_comm] using hv

theorem planeMatrixVelocity_transpose (X : GroupLieAlgebra Iₖ planeCompactGroup) :
    (planeMatrixVelocity X).transpose = -planeMatrixVelocity X := by
  have hX := (LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ _).mp
    (show (show planeCompactRealModel from X).val ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ from
      (show planeCompactRealModel from X).property)
  change (planeComplexificationCLM ((2 : ℝ) • (show planeCompactRealModel from X).val)).transpose = _
  rw [← planeComplexificationCLM_transpose, Matrix.transpose_smul, hX, smul_neg, map_neg]
  rfl

theorem planeSourceRepresentation_differential
    (X : GroupLieAlgebra Iₖ planeCompactGroup) (Y : symmetricTracefree) :
    (finiteRepresentationDifferential inferInstance planeSourceRepresentation
        planeSourceRepresentation_smooth X Y).val =
      planeMatrixVelocity X * Y.val - Y.val * planeMatrixVelocity X := by
  have he := finiteRepresentationDifferential_natural_of_intertwining
    inferInstance inferInstance planeMatrixRepresentation planeSourceRepresentation
    planeMatrixRepresentation_smooth planeSourceRepresentation_smooth
    symmetricTracefree.subtype planeSource_inclusion_intertwines X Y
  change (finiteRepresentationDifferential inferInstance planeSourceRepresentation
      planeSourceRepresentation_smooth X Y).val = _ at he
  rw [he, planeMatrixRepresentation_differential, planeMatrixVelocity_transpose, mul_neg]
  rfl

end ClassicalFPP.SectionFour.RealPlane
