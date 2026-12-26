import ClassicalFPP.SectionSixUnitaryGroupTopology
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! Positive square roots and polar factors for an involutive Hermitian form. -/

noncomputable section
open Matrix
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem involution_conjugate_eq_inverse {R : Type*} [Monoid R]
    (H : R) (hH : H * H = 1) (p : Rˣ) (hp : (p : R) * H * (p : R) = H) :
    H * (p : R) * H = (↑p⁻¹ : R) := by
  apply Units.eq_inv_of_mul_eq_one_right
  calc
    H * (p : R) * H * (p : R) = H * ((p : R) * H * (p : R)) := by
      simp only [mul_assoc]
    _ = 1 := by rw [hp, hH]

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem hermitian_involution_conjugate_sqrt (H P : Matrix J J ℂ)
    (hHstar : star H = H) (hH : H * H = 1) (hP : 0 ≤ P) :
    H * CFC.sqrt P * H = CFC.sqrt (H * P * H) := by
  symm
  apply CFC.sqrt_unique
  · calc
      (H * CFC.sqrt P * H) * (H * CFC.sqrt P * H) =
          H * (CFC.sqrt P * (H * H) * CFC.sqrt P) * H := by
            simp only [mul_assoc]
      _ = H * P * H := by rw [hH, mul_one, CFC.sqrt_mul_sqrt_self P hP]
  · have h := (CFC.sqrt_nonneg P).posSemidef.conjTranspose_mul_mul_same H
    simpa only [← star_eq_conjTranspose, hHstar] using h.nonneg

theorem positive_sqrt_preserves_involutive_form (H : Matrix J J ℂ)
    (hHstar : star H = H) (hH : H * H = 1)
    (p : starFormPreservingUnits H) (hp : 0 ≤ (p.val : Matrix J J ℂ)) :
    star (CFC.sqrt (p.val : Matrix J J ℂ)) * H *
      CFC.sqrt (p.val : Matrix J J ℂ) = H := by
  have hpstar : star (p.val : Matrix J J ℂ) = (p.val : Matrix J J ℂ) :=
    hp.posSemidef.isHermitian
  have hform : (p.val : Matrix J J ℂ) * H * (p.val : Matrix J J ℂ) = H := by
    simpa only [hpstar] using (show star (p.val : Matrix J J ℂ) * H *
      (p.val : Matrix J J ℂ) = H from p.property)
  have hconj : H * CFC.sqrt (p.val : Matrix J J ℂ) * H =
      (CFC.sqrt (p.val : Matrix J J ℂ))⁻¹ := by
    rw [hermitian_involution_conjugate_sqrt H _ hHstar hH hp,
      involution_conjugate_eq_inverse H hH p.val hform, Matrix.coe_units_inv,
      ← hp.posSemidef.inv_sqrt]
  have hunit : IsUnit (CFC.sqrt (p.val : Matrix J J ℂ)) :=
    (CFC.isUnit_sqrt_iff _ hp).mpr p.val.isUnit
  have hHunit : IsUnit H := ⟨⟨H, H, hH, hH⟩, rfl⟩
  have hsstar : star (CFC.sqrt (p.val : Matrix J J ℂ)) =
      CFC.sqrt (p.val : Matrix J J ℂ) := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  rw [hsstar]
  apply hHunit.mul_right_injective
  calc
    H * (CFC.sqrt (p.val : Matrix J J ℂ) * H * CFC.sqrt (p.val : Matrix J J ℂ)) =
        (H * CFC.sqrt (p.val : Matrix J J ℂ) * H) * CFC.sqrt (p.val : Matrix J J ℂ) := by
          simp only [mul_assoc]
    _ = 1 := by
      rw [hconj]
      exact Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunit)
    _ = H * H := hH.symm

theorem star_preserves_involutive_form (H : Matrix J J ℂ) (hH : H * H = 1)
    (g : starFormPreservingUnits H) : star g.val ∈ starFormPreservingUnits H := by
  have hginv : H * star (g.val : Matrix J J ℂ) * H = (↑g.val⁻¹ : Matrix J J ℂ) := by
    apply Units.eq_inv_of_mul_eq_one_right
    calc
      H * star (g.val : Matrix J J ℂ) * H * (g.val : Matrix J J ℂ) =
          H * (star (g.val : Matrix J J ℂ) * H * (g.val : Matrix J J ℂ)) := by
            simp only [mul_assoc]
      _ = 1 := by rw [g.property, hH]
  change star (star (g.val : Matrix J J ℂ)) * H * star (g.val : Matrix J J ℂ) = H
  rw [star_star]
  have hHunit : IsUnit H := ⟨⟨H, H, hH, hH⟩, rfl⟩
  apply hHunit.mul_left_injective
  calc
    (g.val : Matrix J J ℂ) * H * star (g.val : Matrix J J ℂ) * H =
        (g.val : Matrix J J ℂ) * (H * star (g.val : Matrix J J ℂ) * H) := by
          simp only [mul_assoc]
    _ = 1 := by rw [hginv]; exact g.val.val_inv
    _ = H * H := hH.symm

theorem exists_unitary_positive_polar_factors (H : Matrix J J ℂ)
    (hHstar : star H = H) (hH : H * H = 1) (g : starFormPreservingUnits H) :
    ∃ k p : starFormPreservingUnits H,
      (k.val : Matrix J J ℂ) ∈ unitary (Matrix J J ℂ) ∧
      0 ≤ (p.val : Matrix J J ℂ) ∧ g = k * p := by
  let a : starFormPreservingUnits H := ⟨star g.val, star_preserves_involutive_form H hH g⟩ * g
  have ha : 0 ≤ (a.val : Matrix J J ℂ) := (posSemidef_conjTranspose_mul_self _).nonneg
  have hsunit : IsUnit (CFC.sqrt (a.val : Matrix J J ℂ)) :=
    (CFC.isUnit_sqrt_iff _ ha).mpr a.val.isUnit
  let p : starFormPreservingUnits H := ⟨hsunit.unit, by
    change star (hsunit.unit : Matrix J J ℂ) * H * (hsunit.unit : Matrix J J ℂ) = H
    rw [hsunit.unit_spec]
    exact positive_sqrt_preserves_involutive_form H hHstar hH a ha⟩
  have hpval : (p.val : Matrix J J ℂ) = CFC.sqrt (a.val : Matrix J J ℂ) := hsunit.unit_spec
  have hpstar : star p.val = p.val := by
    apply Units.ext
    change star (p.val : Matrix J J ℂ) = (p.val : Matrix J J ℂ)
    rw [hpval]
    exact (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hpsq : p.val * p.val = star g.val * g.val := by
    apply Units.ext
    change (p.val : Matrix J J ℂ) * (p.val : Matrix J J ℂ) = (a.val : Matrix J J ℂ)
    rw [hpval, CFC.sqrt_mul_sqrt_self _ ha]
  let k := g * p⁻¹
  refine ⟨k, p, ?_, hpval ▸ CFC.sqrt_nonneg _, by simp only [k, inv_mul_cancel_right]⟩
  have hk : star k.val * k.val = 1 := by
    change star (g.val * p.val⁻¹) * (g.val * p.val⁻¹) = 1
    rw [star_mul, star_inv, hpstar]
    calc
      p.val⁻¹ * star g.val * (g.val * p.val⁻¹) =
          p.val⁻¹ * (star g.val * g.val) * p.val⁻¹ := by simp only [mul_assoc]
      _ = 1 := by rw [← hpsq]; group
  apply k.val.isUnit.mem_unitary_of_star_mul_self
  exact congrArg Units.val hk

end ClassicalFPP.SectionSix
