import ClassicalFPP.SectionSixComplexSpinLift
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! On the positive determinant subgroup the positive square
root is multiplicative. The corresponding action on the exterior
algebra defines a homomorphism into the Clifford units. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
  ClassicalFPP.SectionSix
open scoped Classical MatrixGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

open Matrix

variable (n : ℕ)

def positiveMatrix : GLPos (Fin n) ℝ →* GL (Fin n) ℂ :=
  (GeneralLinearGroup.map Complex.ofRealHom).comp (GLPos (Fin n) ℝ).subtype

def determinantRoot : GLPos (Fin n) ℝ →* ℂˣ where
  toFun A := Units.mk0 (Real.sqrt A.val.val.det : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr A.property).ne')
  map_one' := by
    apply Units.ext
    change (Real.sqrt (1 : Matrix (Fin n) (Fin n) ℝ).det : ℂ) = 1
    simp
  map_mul' A B := by
    apply Units.ext
    change (Real.sqrt (A.val.val * B.val.val).det : ℂ) =
      (Real.sqrt A.val.val.det : ℂ) * (Real.sqrt B.val.val.det : ℂ)
    rw [Matrix.det_mul, Real.sqrt_mul (le_of_lt (show 0 < A.val.val.det from A.property)),
      Complex.ofReal_mul]

theorem determinantRoot_sq (A : GLPos (Fin n) ℝ) :
    (determinantRoot n A : ℂ) ^ 2 = (positiveMatrix n A).val.det := by
  change (Real.sqrt A.val.val.det : ℂ) ^ 2 = _
  rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt (show 0 < A.val.val.det from A.property))]
  exact Complex.ofRealHom.map_det A.val.val

local notation "C" => CliffordAlgebra (spinPolarizationForm n)
local notation "F" => spinPolarizationCliffordEquiv n

theorem exterior_lift_mul (A B : GL (Fin n) ℂ) (z u : ℂˣ) :
    polarizedCliffordLift n (A * B) (z*u) =
      polarizedCliffordLift n A z * polarizedCliffordLift n B u := by
  apply Units.ext
  apply (F).injective
  rw [Units.val_mul, map_mul]
  apply LinearMap.ext
  intro x
  simp only [End.mul_apply, spinPolarizationCliffordEquiv_apply, polarizedCliffordLift_action,
    Units.val_mul, map_smul, smul_smul, _root_.mul_inv_rev]
  rw [Matrix.toLin'_mul, ← ExteriorAlgebra.map_comp_map]
  rfl

def exteriorLift : GLPos (Fin n) ℝ →* (C)ˣ where
  toFun A := polarizedCliffordLift n (positiveMatrix n A) (determinantRoot n A)
  map_one' := by
    rw [map_one, map_one]
    apply Units.ext
    apply (F).injective
    rw [Units.val_one, map_one]
    apply LinearMap.ext
    intro x
    rw [spinPolarizationCliffordEquiv_apply, polarizedCliffordLift_action, Units.val_one,
      Units.val_one, Matrix.toLin'_one, ExteriorAlgebra.map_id, inv_one, one_smul]
    rfl
  map_mul' A B := by rw [map_mul, map_mul, exterior_lift_mul]

theorem exteriorLift_norm (A : GLPos (Fin n) ℝ) :
    CliffordAlgebra.reverse (exteriorLift n A : C) * (exteriorLift n A : C) = 1 :=
  polarizedCliffordLift_norm_one n _ _ (determinantRoot_sq n A)

theorem exteriorLift_even (A : GLPos (Fin n) ℝ) :
    (exteriorLift n A : C) ∈ CliffordAlgebra.even (spinPolarizationForm n) :=
  polarizedCliffordLift_even n _ _

end ClassicalFPP.SectionSeven
