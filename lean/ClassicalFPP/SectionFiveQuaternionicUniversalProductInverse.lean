import ClassicalFPP.SectionFiveQuaternionicProductMatrixUniversal
import ClassicalFPP.SectionFiveQuaternionicAdjoint

/-! Evaluation of the inverse universal compact product matrix. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix WithConv ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "I" => Fin p ⊕ Fin q
local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)

private local instance : Group Points := AlgHom.convGroup (R := ℂ) (A := B) (C := ℂ)

theorem quaternionicCompactProductUniversal_map_point (f : B →ₐ[ℂ] ℂ) :
    (quaternionicCompactProductUniversal p q).val.map f.toRingHom =
      (quaternionicCompactProductPoints p q (toConv f)).val := by
  change (quaternionicCompactProductMatrix p q).map f.toRingHom =
    rationalDefiningPointMatrix (quaternionicCompactProductDefining p q) (toConv f)
  rw [rationalDefiningPointMatrix_eq, quaternionicCompactProductDefining_coefficients]
  rw [WithConv.ofConv_toConv]
  rfl

theorem quaternionicCompactProductUniversal_inv_map_point (f : B →ₐ[ℂ] ℂ) :
    ((quaternionicCompactProductUniversal p q)⁻¹).val.map f.toRingHom =
      (quaternionicCompactProductPoints p q (toConv f)⁻¹).val := by
  let U := quaternionicCompactProductUniversal p q
  let P := quaternionicCompactProductPoints p q (toConv f)
  have hM : U.val.map f.toRingHom = P.val :=
    quaternionicCompactProductUniversal_map_point p q f
  have hright : P.val * ((U⁻¹).val.map f.toRingHom) = 1 := by
    have hu : U.val * (U⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel U)
    have hf := congrArg (fun M : Matrix (I ⊕ I) (I ⊕ I) B ↦ M.map f.toRingHom) hu
    rw [Matrix.map_mul (f := f.toRingHom),
      Matrix.map_one _ (map_zero f.toRingHom) (map_one f.toRingHom)] at hf
    rw [hM] at hf
    exact hf
  have hpoint : P.val * (P⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel P)
  simpa only [U, P, map_inv] using Matrix.right_inv_eq_right_inv hright hpoint

end ClassicalFPP.SectionFive
