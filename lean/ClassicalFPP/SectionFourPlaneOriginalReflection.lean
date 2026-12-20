import ClassicalFPP.SectionFourPlaneOriginalSourceCartan
import ClassicalFPP.RealMatrixAdjoint

/-! The original inducing reflection exchanges the two noncompact root operators. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance reflectionReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance reflectionTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "O₂" => planeOriginalPlaneCompact
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  [LieRingModule planeLie D] [LieModule ℂ planeLie D]
  (ρ : Representation ℂ O₂ D)
  (h : IsHarishChandraModule (IG := I₂) (IK := Iₒ) (O₂).subtype ρ
    ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))

include h in
theorem planeOriginalInducing_matrix_covariant (B : O₂)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (d : D) :
    ρ B (planeUntwistedAction X d) =
      planeUntwistedAction
        (realMatrixLieInclusion B.val.val * X * realMatrixLieInclusion B.val.inv) (ρ B d) := by
  let E := generalLinearMatrixLieEquiv (I := Fin 2)
  have hc := h.2.2.2.2.1 B (E.symm X) d
  change ρ B (planeUntwistedAction (E (E.symm X)) d) =
    planeUntwistedAction (E (complexifiedGroupAdjoint (I := I₂) (O₂).subtype B
      (E.symm X))) (ρ B d) at hc
  dsimp only [E] at hc
  rw [LieEquiv.apply_symm_apply, generalLinearMatrixLieEquiv_complexifiedAdjoint,
    LieEquiv.apply_symm_apply] at hc
  exact hc

private theorem planeReflection_inv_val :
    planeOriginalPlaneReflection.val.inv = !![1, 0; 0, -1] := by
  have hi : planeOriginalPlaneReflection⁻¹ = planeOriginalPlaneReflection :=
    inv_eq_of_mul_eq_one_right planeOriginalPlaneReflection_square
  exact (congrArg (fun B : O₂ ↦ B.val.val) hi).trans planeOriginalPlaneReflection_val

theorem planeTracelessProjection_val (X : planeLie) : planeTracelessProjection X.val = X := by
  have ht : X.val 0 0 + X.val 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_succ] using X.property
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeTracelessProjection] <;> linear_combination ht / 2

include h in
theorem planeOriginalInducing_reflection_root (d : D) :
    ρ planeOriginalPlaneReflection ⁅planeE, d⁆ = ⁅planeF, ρ planeOriginalPlaneReflection d⁆ ∧
    ρ planeOriginalPlaneReflection ⁅planeF, d⁆ = ⁅planeE, ρ planeOriginalPlaneReflection d⁆ := by
  have he := planeOriginalInducing_matrix_covariant ρ h planeOriginalPlaneReflection planeE.val d
  have hf := planeOriginalInducing_matrix_covariant ρ h planeOriginalPlaneReflection planeF.val d
  have hE : realMatrixLieInclusion planeOriginalPlaneReflection.val.val * planeE.val *
      realMatrixLieInclusion planeOriginalPlaneReflection.val.inv = planeF.val := by
    rw [planeOriginalPlaneReflection_val, planeReflection_inv_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [planeE, planeF, realMatrixLieInclusion, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  have hF : realMatrixLieInclusion planeOriginalPlaneReflection.val.val * planeF.val *
      realMatrixLieInclusion planeOriginalPlaneReflection.val.inv = planeE.val := by
    rw [planeOriginalPlaneReflection_val, planeReflection_inv_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [planeE, planeF, realMatrixLieInclusion, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  rw [hE] at he
  rw [hF] at hf
  change ρ planeOriginalPlaneReflection ⁅planeTracelessProjection planeE.val, d⁆ =
    ⁅planeTracelessProjection planeF.val, ρ planeOriginalPlaneReflection d⁆ at he
  change ρ planeOriginalPlaneReflection ⁅planeTracelessProjection planeF.val, d⁆ =
    ⁅planeTracelessProjection planeE.val, ρ planeOriginalPlaneReflection d⁆ at hf
  simpa only [planeTracelessProjection_val] using And.intro he hf

end ClassicalFPP.SectionFour.RealPlane
