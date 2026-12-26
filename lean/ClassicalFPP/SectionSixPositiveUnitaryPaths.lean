import ClassicalFPP.SectionSixUnitaryPolar
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Connected.PathConnected

/-! Paths from the identity to the positive factors of an indefinite unitary group. -/

noncomputable section
open Matrix Topology
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem involution_quotient_preserves_form {R : Type*} [Monoid R] [StarMul R]
    (h a : Rˣ) (hhstar : star h = h) (hh : h * h = 1) (ha : star a = a)
    (hc : Commute a (h * a * h)) :
    star (a * (h * a * h)⁻¹) * h * (a * (h * a * h)⁻¹) = h := by
  have hinv : h⁻¹ = h := (inv_eq_iff_mul_eq_one).mpr hh
  have hs : star (a * (h * a * h)⁻¹) = a * (h * a * h)⁻¹ := by
    simp only [star_mul, star_inv, hhstar, ha]
    simpa only [mul_assoc] using hc.inv_right.eq.symm
  rw [hs]
  have hleft (x : Rˣ) : h * (h * x) = x := by rw [← mul_assoc, hh, one_mul]
  simp only [_root_.mul_inv_rev, hinv, mul_assoc, inv_mul_cancel_left, hleft,
    mul_inv_cancel_left, mul_one]

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem positive_form_square_joined_one (H : Matrix J J ℂ)
    (hHstar : star H = H) (hH : H * H = 1)
    (q : starFormPreservingUnits H) (hq : 0 ≤ (q.val : Matrix J J ℂ)) :
    Joined (1 : starFormPreservingUnits H) (q * q) := by
  let h : (Matrix J J ℂ)ˣ := ⟨H, H, hH, hH⟩
  have hh : h * h = 1 := Units.ext hH
  have hhstar : star h = h := Units.ext hHstar
  have hqstar : star q.val = q.val := Units.ext hq.posSemidef.isHermitian
  have hform : (q.val : Matrix J J ℂ) * H * (q.val : Matrix J J ℂ) = H := by
    simpa only [← Units.coe_star, hqstar] using
      (show star (q.val : Matrix J J ℂ) * H * (q.val : Matrix J J ℂ) = H from q.property)
  have hconj : h * q.val * h = q.val⁻¹ :=
    Units.ext (involution_conjugate_eq_inverse H hH q.val hform)
  have hqpos : (q.val : Matrix J J ℂ).PosDef :=
    hq.posSemidef.posDef_iff_isUnit.mpr q.val.isUnit
  let A (t : unitInterval) : Matrix J J ℂ :=
    (1 - (t : ℝ)) • (1 : Matrix J J ℂ) + (t : ℝ) • (q.val : Matrix J J ℂ)
  have hApos (t : unitInterval) : (A t).PosDef := by
    by_cases ht : (t : ℝ) = 0
    · simpa only [A, ht, sub_zero, one_smul, zero_smul, add_zero] using
        (Matrix.PosDef.one : (1 : Matrix J J ℂ).PosDef)
    · exact Matrix.PosDef.posSemidef_add
        ((Matrix.PosSemidef.one : (1 : Matrix J J ℂ).PosSemidef).smul
          (sub_nonneg.mpr t.property.2))
        (hqpos.smul (lt_of_le_of_ne t.property.1 (Ne.symm ht)))
  let a (t : unitInterval) : (Matrix J J ℂ)ˣ := (hApos t).isUnit.unit
  have haval (t : unitInterval) : (a t : Matrix J J ℂ) = A t := (hApos t).isUnit.unit_spec
  have hastar (t : unitInterval) : star (a t) = a t := by
    apply Units.ext
    simp only [Units.coe_star, haval]
    exact (hApos t).isHermitian
  have hconjA (t : unitInterval) : ((h * a t * h : (Matrix J J ℂ)ˣ) : Matrix J J ℂ) =
      (1 - (t : ℝ)) • (1 : Matrix J J ℂ) + (t : ℝ) • (↑q.val⁻¹ : Matrix J J ℂ) := by
    change H * (a t : Matrix J J ℂ) * H = _
    rw [haval]
    calc
      H * A t * H = (1 - (t : ℝ)) • (H * 1 * H) +
          (t : ℝ) • (H * (q.val : Matrix J J ℂ) * H) := by
            simp only [A, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      _ = _ := by rw [mul_one, hH, involution_conjugate_eq_inverse H hH q.val hform]
  have hacomm (t : unitInterval) : Commute (a t) (h * a t * h) := by
    apply Commute.units_of_val
    rw [haval, hconjA]
    apply Commute.add_left
    · exact (Commute.one_left _).smul_left _
    · apply Commute.smul_left
      exact ((Commute.one_right _).smul_right _).add_right
        ((Commute.refl (q.val : Matrix J J ℂ)).units_inv_right.smul_right _)
  let f (t : unitInterval) : starFormPreservingUnits H :=
    ⟨a t * (h * a t * h)⁻¹, by
      change star ((a t * (h * a t * h)⁻¹ : (Matrix J J ℂ)ˣ) : Matrix J J ℂ) * H *
        ((a t * (h * a t * h)⁻¹ : (Matrix J J ℂ)ˣ) : Matrix J J ℂ) = H
      exact congrArg Units.val
        (involution_quotient_preserves_form h (a t) hhstar hh (hastar t) (hacomm t))⟩
  have hacont : Continuous a := by
    apply (Units.isOpenEmbedding_val (R := Matrix J J ℂ)).isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def, haval]
    dsimp only [A]
    fun_prop
  have ha0 : a 0 = 1 := by
    apply Units.ext
    rw [haval]
    change (1 - (0 : ℝ)) • (1 : Matrix J J ℂ) + (0 : ℝ) • (q.val : Matrix J J ℂ) = 1
    simp only [sub_zero, one_smul, zero_smul, add_zero]
  have ha1 : a 1 = q.val := by
    apply Units.ext
    rw [haval]
    change (1 - (1 : ℝ)) • (1 : Matrix J J ℂ) + (1 : ℝ) • (q.val : Matrix J J ℂ) = _
    simp only [sub_self, zero_smul, one_smul, zero_add]
  refine ⟨{
    toFun := f
    continuous_toFun := ?_
    source' := ?_
    target' := ?_ }⟩
  · apply IsInducing.subtypeVal.continuous_iff.mpr
    exact hacont.mul ((continuous_const.mul hacont).mul continuous_const).inv
  · apply Subtype.ext
    change a 0 * (h * a 0 * h)⁻¹ = 1
    rw [ha0, mul_one, hh, inv_one, mul_one]
  · apply Subtype.ext
    change a 1 * (h * a 1 * h)⁻¹ = q.val * q.val
    rw [ha1, hconj, inv_inv]

theorem positive_form_joined_one (H : Matrix J J ℂ)
    (hHstar : star H = H) (hH : H * H = 1)
    (p : starFormPreservingUnits H) (hp : 0 ≤ (p.val : Matrix J J ℂ)) :
    Joined (1 : starFormPreservingUnits H) p := by
  have hsunit := (CFC.isUnit_sqrt_iff (p.val : Matrix J J ℂ) hp).mpr p.val.isUnit
  let q : starFormPreservingUnits H := ⟨hsunit.unit, by
    change star (hsunit.unit : Matrix J J ℂ) * H * (hsunit.unit : Matrix J J ℂ) = H
    rw [hsunit.unit_spec]
    exact positive_sqrt_preserves_involutive_form H hHstar hH p hp⟩
  have hqval : (q.val : Matrix J J ℂ) = CFC.sqrt (p.val : Matrix J J ℂ) := hsunit.unit_spec
  have hq : 0 ≤ (q.val : Matrix J J ℂ) := hqval ▸ CFC.sqrt_nonneg _
  have hsquare : q * q = p := by
    apply Subtype.ext
    apply Units.ext
    change (q.val : Matrix J J ℂ) * (q.val : Matrix J J ℂ) = (p.val : Matrix J J ℂ)
    rw [hqval, CFC.sqrt_mul_sqrt_self _ hp]
  simpa only [hsquare] using positive_form_square_joined_one H hHstar hH q hq

end ClassicalFPP.SectionSix
