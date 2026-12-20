import ClassicalFPP.SplitSymplecticEndRankOneFactorization
import ClassicalFPP.SplitSymplecticEndRealLineCharacter
import ClassicalFPP.SplitSymplecticEndLineParameterCharacter

/-!
# The rank-one symplectic parabolic action on its unipotent radical

Conjugation by an upper triangular special-linear matrix scales its upper
unipotent coordinate by the square of its action on the standard line. The
rank-one symplectic identification transports this identity to the original
real-line parabolic.
-/

noncomputable section
open Matrix ClassicalFPP.SplitSymplecticEnd
open Langlands.RealCoveringGroups

set_option autoImplicit false

/-- An upper triangular special-linear matrix with upper-left entry `a`
conjugates the upper unipotent parameter `z` to `a² z`. -/
theorem sl2_upper_conjugates_unipotent
    (b : sl2UpperTriangular) (z : ℝ) :
    (b : RealCoveringGroup.RealSL 2) * sl2Unipotent z *
        (b : RealCoveringGroup.RealSL 2)⁻¹ =
      sl2Unipotent (((b : RealCoveringGroup.RealSL 2) 0 0) ^ 2 * z) := by
  have hb : (b : RealCoveringGroup.RealSL 2) 1 0 = 0 := b.property
  have hd := (b : RealCoveringGroup.RealSL 2).property
  rw [Matrix.det_fin_two] at hd
  simp only [hb, mul_zero, sub_zero] at hd
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Unipotent, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single, hb] <;>
    nlinarith [hd]

/-- The upper-left entry in special-linear coordinates is the original
scalar by which the rank-one parabolic acts on its distinguished line. -/
theorem rank_one_realLineScalar_eq_SL2_upper_left
    (p : realLineParabolic 1 0) :
    realLineScalar 1 0 p =
      (real_symplectic_fin_one_SL2_homeomorph p.val).val 0 0 := by
  rfl

/-- The upper-unipotent subgroup in the original rank-one symplectic group. -/
def rankOneSymplecticUnipotent (z : ℝ) :
    Matrix.symplecticGroup (Fin 1) ℝ :=
  real_symplectic_fin_one_SL2_homeomorph.symm (sl2Unipotent z)

/-- The original line parabolic acts on the rank-one unipotent coordinate
by the square of its line character. -/
theorem rank_one_real_parabolic_conjugates_unipotent
    (p : realLineParabolic 1 0) (z : ℝ) :
    (p : Matrix.symplecticGroup (Fin 1) ℝ) *
        rankOneSymplecticUnipotent z *
        (p : Matrix.symplecticGroup (Fin 1) ℝ)⁻¹ =
      rankOneSymplecticUnipotent ((realLineScalar 1 0 p) ^ 2 * z) := by
  let E := real_symplectic_fin_one_SL2_homeomorph
  have hp : E p.val ∈ sl2UpperTriangular := by
    change (E p.val).val 1 0 = 0
    exact (rank_one_real_line_parabolic_iff_SL2_upper_triangular p.val).mp p.property
  let b : sl2UpperTriangular := ⟨E p.val, hp⟩
  apply E.injective
  change E (p.val * E.symm (sl2Unipotent z) * p.val⁻¹) =
    E (E.symm (sl2Unipotent ((realLineScalar 1 0 p) ^ 2 * z)))
  simp only [map_mul, map_inv, E.apply_symm_apply]
  rw [rank_one_realLineScalar_eq_SL2_upper_left]
  exact sl2_upper_conjugates_unipotent b z

/-- The parameter-one split character is the positive square root of the
absolute value of the one-dimensional conjugation determinant. -/
theorem rank_one_parameter_one_eq_positive_half_modulus
    (p : realLineParabolic 1 0) :
    ((realLineParameterCharacter 1 0 1 p : ℂ)) =
      ((|realLineScalar 1 0 p| : ℝ) : ℂ) := by
  rw [realLineParameterCharacter_apply]
  simp only [one_mul]
  rw [← Complex.ofReal_exp]
  change ((Real.exp (Real.log (realLineScalar 1 0 p)) : ℝ) : ℂ) =
    ((|realLineScalar 1 0 p| : ℝ) : ℂ)
  rw [Real.exp_log_eq_abs (realLineScalar_ne_zero 1 0 p)]

/-- In rank one, shifting the split parameter by the half-sum of positive
roots multiplies the unnormalized character by the positive half-modulus. -/
theorem rank_one_normalized_parameter_value (x : ℂ)
    (p : realLineParabolic 1 0) :
    (realLineParameterCharacter 1 0 (x + 1) p : ℂ) =
      (realLineParameterCharacter 1 0 x p : ℂ) *
        ((|realLineScalar 1 0 p| : ℝ) : ℂ) := by
  rw [realLineParameterCharacter_apply,
    realLineParameterCharacter_apply]
  rw [add_mul, Complex.exp_add]
  have h := rank_one_parameter_one_eq_positive_half_modulus p
  rw [realLineParameterCharacter_apply, one_mul] at h
  rw [one_mul, h]
