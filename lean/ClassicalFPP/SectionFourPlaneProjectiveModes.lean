import ClassicalFPP.SectionFourPlaneProjectiveFunctions

/-! Circle weights of the projective-line representation. -/

noncomputable section

open scoped MatrixGroups ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "G" => Matrix.GeneralLinearGroup (Fin 2) ℝ
local notation "e" => (Matrix.GeneralLinearGroup.toLin' Complex.basisOneI).trans
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ ℂ)

/-- The standard rotation of the plane in the real basis $(1,i)$. -/
def planeMatrixRotation : Circle →* G :=
  (e).symm.toMonoidHom.comp
    { toFun t := (rotation t).toLinearEquiv
      map_one' := by
        apply LinearEquiv.ext
        intro z
        change rotation 1 z = z
        simp
      map_mul' s t := by
        apply LinearEquiv.ext
        intro z
        change rotation (s * t) z = rotation s (rotation t z)
        simp [mul_assoc] }

/-- Reflection across the real axis in the real basis $(1,i)$. -/
def planeMatrixReflection : G := (e).symm Complex.conjLIE.toLinearEquiv

private theorem planeMatrixRotation_linear (t : Circle) (z : ℂ) :
    planeRealLinear (planeMatrixRotation t) z = (t : ℂ) * z := by
  change (e) ((e).symm (rotation t).toLinearEquiv) z = (t : ℂ) * z
  rw [MulEquiv.apply_symm_apply]
  exact rotation_apply t z

private theorem planeMatrixReflection_linear (z : ℂ) :
    planeRealLinear planeMatrixReflection z = conj z :=
  congrArg (fun T : ℂ ≃ₗ[ℝ] ℂ ↦ T z) ((e).apply_symm_apply Complex.conjLIE.toLinearEquiv)

theorem planeProjectiveCircleMap_rotation (t u : Circle) :
    planeProjectiveCircleMap (planeMatrixRotation t) u = t * u := by
  apply Circle.ext
  rw [planeProjectiveCircleMap_coe, planeMatrixRotation_linear, norm_mul, Circle.norm_coe,
    Circle.norm_coe, mul_one, inv_one, one_smul, Circle.coe_mul]

theorem planeProjectiveCircleMap_reflection (u : Circle) :
    planeProjectiveCircleMap planeMatrixReflection u = u⁻¹ := by
  apply Circle.ext
  rw [planeProjectiveCircleMap_coe, planeMatrixReflection_linear, RCLike.norm_conj,
    Circle.norm_coe, inv_one, one_smul, Circle.coe_inv_eq_conj]

theorem planeMatrixReflection_inv : planeMatrixReflection⁻¹ = planeMatrixReflection := by
  apply (e).injective
  simp only [map_inv, planeMatrixReflection, MulEquiv.apply_symm_apply]
  ext z
  rfl

/-- The even mode of exponent $2m$ represented by the function $z^{2m}-1$. -/
def planeProjectiveMode (m : ℤ) : planeBasedEvenFunctions :=
  ⟨⟨fun u ↦ ((u ^ (2 * m) : Circle) : ℂ) - 1, by
      have hc : Continuous (fun u : Circle ↦ u ^ (2 * m)) := continuous_zpow _
      exact ((continuous_subtype_val : Continuous ((↑) : Circle → ℂ)).comp hc).sub continuous_const⟩, by
    constructor
    · change (((1 : Circle) ^ (2 * m) : Circle) : ℂ) - 1 = 0
      rw [one_zpow, Circle.coe_one, sub_self]
    · intro u
      have hu : -u = (-1 : Circle) * u := by apply Circle.ext; simp
      have he : (-1 : Circle) ^ (2 * m) = 1 := by
        rw [zpow_mul]
        simp
      change (((-u) ^ (2 * m) : Circle) : ℂ) - 1 = ((u ^ (2 * m) : Circle) : ℂ) - 1
      rw [hu, mul_zpow, he, one_mul]⟩

@[simp] theorem planeProjectiveMode_apply (m : ℤ) (u : Circle) :
    (planeProjectiveMode m).val u = ((u : ℂ) ^ (2 * m)) - 1 := by
  change ((u ^ (2 * m) : Circle) : ℂ) - 1 = _
  rw [Circle.coe_zpow]

/-- Pullback by rotation acts on the even mode by the character of
weight $-2m$. -/
theorem planeProjectiveMode_rotation (m : ℤ) (t : Circle) :
    planeProjectiveFunctionRepresentation (planeMatrixRotation t) (planeProjectiveMode m) =
      (t : ℂ) ^ (-(2 * m)) • planeProjectiveMode m := by
  apply Subtype.ext
  ext u
  rw [planeProjectiveFunctionRepresentation_apply, ← map_inv, planeProjectiveCircleMap_rotation,
    planeProjectiveCircleMap_rotation, planeProjectiveMode_apply, planeProjectiveMode_apply]
  change _ = (t : ℂ) ^ (-(2 * m)) * (planeProjectiveMode m).val u
  rw [planeProjectiveMode_apply]
  simp only [Circle.coe_mul, Circle.coe_inv, Circle.coe_one, mul_one, smul_eq_mul,
    mul_zpow, inv_zpow, zpow_neg]
  ring

/-- Reflection exchanges the two opposite even modes. -/
theorem planeProjectiveMode_reflection (m : ℤ) :
    planeProjectiveFunctionRepresentation planeMatrixReflection (planeProjectiveMode m) =
      planeProjectiveMode (-m) := by
  apply Subtype.ext
  ext u
  rw [planeProjectiveFunctionRepresentation_apply, planeMatrixReflection_inv,
    planeProjectiveCircleMap_reflection, planeProjectiveCircleMap_reflection,
    planeProjectiveMode_apply, planeProjectiveMode_apply, planeProjectiveMode_apply]
  simp only [Circle.coe_inv, Circle.coe_one, inv_one, one_zpow, sub_self, sub_zero,
    mul_neg, zpow_neg, inv_zpow]

end ClassicalFPP.SectionFour.RealPlane
