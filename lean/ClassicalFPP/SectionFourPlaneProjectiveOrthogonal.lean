import ClassicalFPP.SectionFourPlaneProjectiveModes
import ClassicalFPP.SectionFourPlaneDiscreteSeriesRotationTangent

/-! Identification of the projective-line rotations and reflection with
the original orthogonal plane. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups
open scoped MatrixGroups ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "G" => Matrix.GeneralLinearGroup (Fin 2) ℝ
private def planeLinearEquiv : G ≃* (ℂ ≃ₗ[ℝ] ℂ) := (Matrix.GeneralLinearGroup.toLin' Complex.basisOneI).trans
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ ℂ)

private theorem realMatrix_of_planeRealLinear (g : G) :
    LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (planeRealLinear g) = g.val := by
  change LinearMap.toMatrixAlgEquiv Complex.basisOneI
    (Matrix.toLinAlgEquiv Complex.basisOneI g.val) = g.val
  exact LinearMap.toMatrixAlgEquiv_toLinAlgEquiv _ _

/-- The projective-line rotation has the usual real matrix in the ordered
basis $(1,i)$. -/
theorem planeMatrixRotation_val (z : Circle) :
    (planeMatrixRotation z).val = !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] := by
  rw [← realMatrix_of_planeRealLinear]
  have h : planeRealLinear (planeMatrixRotation z) = (_root_.rotation z).toLinearEquiv := by
    exact congrArg (fun T : ℂ ≃ₗ[ℝ] ℂ ↦ T.toLinearMap)
      (planeLinearEquiv.apply_symm_apply (_root_.rotation z).toLinearEquiv)
  rw [h, _root_.toMatrix_rotation]
  rfl

/-- The coordinate reflection in the original compact plane is the
reflection used in the projective-line realization. -/
theorem planeOriginalPlaneReflection_eq_planeMatrixReflection :
    planeOriginalPlaneReflection.val = planeMatrixReflection := by
  apply Units.ext
  rw [planeOriginalPlaneReflection_val, ← realMatrix_of_planeRealLinear]
  have h : planeRealLinear planeMatrixReflection = Complex.conjLIE.toLinearEquiv := by
    exact congrArg (fun T : ℂ ≃ₗ[ℝ] ℂ ↦ T.toLinearMap)
      (planeLinearEquiv.apply_symm_apply Complex.conjLIE.toLinearEquiv)
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]

/-- The original circle uses the clockwise orientation in the coordinate
$x+iy$. -/
theorem planeDiscreteCircleRotation_eq_planeMatrixRotation (t : ℝ) :
    (planeDiscreteCircleRotation t).val = planeMatrixRotation (Circle.exp (-t)) := by
  apply Units.ext
  have h := planeDiscreteCircleRotation_matrix t
  have hmat : (planeDiscreteCircleRotation t).val.val = (sl2Rotation t).val := by
    ext i j
    simpa [planeDiscreteCompactMatrix_apply] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M i j).re) h
  rw [hmat, planeMatrixRotation_val, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Rotation, Real.cos_neg, Real.sin_neg]

end ClassicalFPP.SectionFour.RealPlane

