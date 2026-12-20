import ClassicalFPP.SectionFourPlaneDiscreteSeriesCircleCovariance
import ClassicalFPP.SectionFourPlaneOriginalCovariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjoint

/-! Adjoint rotation identities in the original plane matrix coordinates. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "𝔤₂" => GroupLieAlgebra I₂ (Matrix.GeneralLinearGroup (Fin 2) ℝ)

/-- The actual complexified plane adjoint is conjugation by the defining
complex orthogonal matrix. -/
theorem planeDiscreteCompact_complexifiedAdjoint
    (g : planeOriginalPlaneCompact) (Z : ℂ ⊗[ℝ] 𝔤₂) :
    generalLinearMatrixLieEquiv
      (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype g Z) =
      planeDiscreteCompactMatrix g * generalLinearMatrixLieEquiv Z *
        planeDiscreteCompactMatrix g⁻¹ := by
  have hm (A B : Matrix (Fin 2) (Fin 2) ℝ) :
      realMatrixLieInclusion (A * B) =
        realMatrixLieInclusion A * realMatrixLieInclusion B :=
    map_mul ((Algebra.ofId ℝ ℂ).mapMatrix) A B
  have hg : realMatrixLieInclusion (planeOriginalPlaneCompact.subtype g).val =
      planeDiscreteCompactMatrix g := rfl
  have hi : realMatrixLieInclusion ((planeOriginalPlaneCompact.subtype g)⁻¹).val =
      planeDiscreteCompactMatrix g⁻¹ := rfl
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add Z Z' hZ hZ' => simp only [map_add, Matrix.mul_add, Matrix.add_mul, hZ, hZ']
  | tmul z X =>
    rw [complexifiedGroupAdjoint_tmul, generalLinearMatrixLieEquiv_tmul,
      unitsLieAlgebraEquiv_lieAdjoint, generalLinearMatrixLieEquiv_tmul, hm, hm, hg, hi]
    simp only [Matrix.mul_smul, Matrix.smul_mul]

private def rotationMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  planeDiscreteCompactMatrix (planeDiscreteCircleRotation t)

private theorem rotationScalar_inverse (t : ℝ) :
    circlePositiveScalar t * circleNegativeScalar t = 1 := by
  have h : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  dsimp [circlePositiveScalar, circleNegativeScalar]
  calc
    _ = (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 := by
      ring_nf
      simp [Complex.I_sq]
    _ = 1 := h

theorem rotationMatrix_mul_E (t : ℝ) :
    rotationMatrix t * planeE.val = circlePositiveScalar t • planeE.val := by
  rw [rotationMatrix, planeDiscreteCircleRotation_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Rotation, planeE, circlePositiveScalar, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem rotationMatrix_mul_F (t : ℝ) :
    rotationMatrix t * planeF.val = circleNegativeScalar t • planeF.val := by
  rw [rotationMatrix, planeDiscreteCircleRotation_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Rotation, planeF, circleNegativeScalar, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem E_mul_rotationMatrix (t : ℝ) :
    planeE.val * rotationMatrix t = circleNegativeScalar t • planeE.val := by
  rw [rotationMatrix, planeDiscreteCircleRotation_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Rotation, planeE, circleNegativeScalar, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem F_mul_rotationMatrix (t : ℝ) :
    planeF.val * rotationMatrix t = circlePositiveScalar t • planeF.val := by
  rw [rotationMatrix, planeDiscreteCircleRotation_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Rotation, planeF, circlePositiveScalar, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem rotationMatrix_mul_H (t : ℝ) :
    rotationMatrix t * planeH.val = planeH.val * rotationMatrix t := by
  rw [rotationMatrix, planeDiscreteCircleRotation_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Rotation, planeH, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Rotation conjugation fixes the compact Cartan matrix. -/
theorem rotationMatrix_adjoint_H (t : ℝ) :
    rotationMatrix t * planeH.val = planeH.val * rotationMatrix t :=
  rotationMatrix_mul_H t

/-- Rotation conjugation has weight two on the positive root matrix. -/
theorem rotationMatrix_adjoint_E (t : ℝ) :
    rotationMatrix t * planeE.val =
      circlePositiveScalar t ^ 2 • (planeE.val * rotationMatrix t) := by
  rw [rotationMatrix_mul_E, E_mul_rotationMatrix, smul_smul]
  congr 1
  symm
  calc
    circlePositiveScalar t ^ 2 * circleNegativeScalar t =
        circlePositiveScalar t *
          (circlePositiveScalar t * circleNegativeScalar t) := by ring
    _ = circlePositiveScalar t := by rw [rotationScalar_inverse]; ring

/-- Rotation conjugation has weight minus two on the negative root matrix. -/
theorem rotationMatrix_adjoint_F (t : ℝ) :
    rotationMatrix t * planeF.val =
      circleNegativeScalar t ^ 2 • (planeF.val * rotationMatrix t) := by
  rw [rotationMatrix_mul_F, F_mul_rotationMatrix, smul_smul]
  congr 1
  symm
  calc
    circleNegativeScalar t ^ 2 * circlePositiveScalar t =
        circleNegativeScalar t *
          (circlePositiveScalar t * circleNegativeScalar t) := by ring
    _ = circleNegativeScalar t := by rw [rotationScalar_inverse]; ring

private theorem reflectionMatrix_eq :
    planeDiscreteCompactMatrix planeOriginalPlaneReflection =
      (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeDiscreteCompactMatrix_apply, planeOriginalPlaneReflection_val]

/-- Reflection reverses the compact Cartan matrix by conjugation. -/
theorem reflectionMatrix_adjoint_H :
    planeDiscreteCompactMatrix planeOriginalPlaneReflection * planeH.val =
      -planeH.val * planeDiscreteCompactMatrix planeOriginalPlaneReflection := by
  rw [reflectionMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeH, Matrix.mul_apply, Fin.sum_univ_two]

/-- Reflection exchanges the two plane root matrices. -/
theorem reflectionMatrix_adjoint_E :
    planeDiscreteCompactMatrix planeOriginalPlaneReflection * planeE.val =
      planeF.val * planeDiscreteCompactMatrix planeOriginalPlaneReflection := by
  rw [reflectionMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeE, planeF, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Reflection exchanges the two plane root matrices. -/
theorem reflectionMatrix_adjoint_F :
    planeDiscreteCompactMatrix planeOriginalPlaneReflection * planeF.val =
      planeE.val * planeDiscreteCompactMatrix planeOriginalPlaneReflection := by
  rw [reflectionMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeE, planeF, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem compactMatrix_mul_inv (g : planeOriginalPlaneCompact) :
    planeDiscreteCompactMatrix g * planeDiscreteCompactMatrix g⁻¹ = 1 := by
  rw [← map_mul]
  simp

/-- The actual complexified group adjoint fixes the compact Cartan matrix
under rotation. -/
theorem planeDiscreteCircleRotation_adjoint_H (t : ℝ) :
    generalLinearMatrixLieEquiv
      (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
        (planeDiscreteCircleRotation t)
        ((generalLinearMatrixLieEquiv (I := Fin 2)).symm planeH.val)) =
      planeH.val := by
  rw [planeDiscreteCompact_complexifiedAdjoint, LieEquiv.apply_symm_apply]
  change rotationMatrix t * planeH.val *
    planeDiscreteCompactMatrix (planeDiscreteCircleRotation t)⁻¹ = planeH.val
  rw [rotationMatrix_adjoint_H, Matrix.mul_assoc, rotationMatrix, compactMatrix_mul_inv]
  simp

/-- The actual complexified group adjoint has circle weight two on the
positive plane root matrix. -/
theorem planeDiscreteCircleRotation_adjoint_E (t : ℝ) :
    generalLinearMatrixLieEquiv
      (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
        (planeDiscreteCircleRotation t)
        ((generalLinearMatrixLieEquiv (I := Fin 2)).symm planeE.val)) =
      circlePositiveScalar t ^ 2 • planeE.val := by
  rw [planeDiscreteCompact_complexifiedAdjoint, LieEquiv.apply_symm_apply]
  change rotationMatrix t * planeE.val *
    planeDiscreteCompactMatrix (planeDiscreteCircleRotation t)⁻¹ = _
  rw [rotationMatrix_adjoint_E, Matrix.smul_mul, Matrix.mul_assoc, rotationMatrix,
    compactMatrix_mul_inv, Matrix.mul_one]

/-- The actual complexified group adjoint has circle weight minus two on
the negative plane root matrix. -/
theorem planeDiscreteCircleRotation_adjoint_F (t : ℝ) :
    generalLinearMatrixLieEquiv
      (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
        (planeDiscreteCircleRotation t)
        ((generalLinearMatrixLieEquiv (I := Fin 2)).symm planeF.val)) =
      circleNegativeScalar t ^ 2 • planeF.val := by
  rw [planeDiscreteCompact_complexifiedAdjoint, LieEquiv.apply_symm_apply]
  change rotationMatrix t * planeF.val *
    planeDiscreteCompactMatrix (planeDiscreteCircleRotation t)⁻¹ = _
  rw [rotationMatrix_adjoint_F, Matrix.smul_mul, Matrix.mul_assoc, rotationMatrix,
    compactMatrix_mul_inv, Matrix.mul_one]

/-- The actual complexified group adjoint reverses the Cartan matrix under
the original coordinate reflection. -/
theorem planeOriginalPlaneReflection_adjoint_H :
    generalLinearMatrixLieEquiv
      (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
        planeOriginalPlaneReflection
        ((generalLinearMatrixLieEquiv (I := Fin 2)).symm planeH.val)) =
      -planeH.val := by
  rw [planeDiscreteCompact_complexifiedAdjoint, LieEquiv.apply_symm_apply,
    reflectionMatrix_adjoint_H, Matrix.mul_assoc, compactMatrix_mul_inv]
  simp

/-- The actual complexified group adjoint exchanges the root matrices
under the original coordinate reflection. -/
theorem planeOriginalPlaneReflection_adjoint_E :
    generalLinearMatrixLieEquiv
      (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
        planeOriginalPlaneReflection
        ((generalLinearMatrixLieEquiv (I := Fin 2)).symm planeE.val)) =
      planeF.val := by
  rw [planeDiscreteCompact_complexifiedAdjoint, LieEquiv.apply_symm_apply,
    reflectionMatrix_adjoint_E, Matrix.mul_assoc, compactMatrix_mul_inv]
  simp

/-- The actual complexified group adjoint exchanges the root matrices
under the original coordinate reflection. -/
theorem planeOriginalPlaneReflection_adjoint_F :
    generalLinearMatrixLieEquiv
      (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
        planeOriginalPlaneReflection
        ((generalLinearMatrixLieEquiv (I := Fin 2)).symm planeF.val)) =
      planeE.val := by
  rw [planeDiscreteCompact_complexifiedAdjoint, LieEquiv.apply_symm_apply,
    reflectionMatrix_adjoint_F, Matrix.mul_assoc, compactMatrix_mul_inv]
  simp

end ClassicalFPP.SectionFour.RealPlane
