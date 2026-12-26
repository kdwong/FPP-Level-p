import ClassicalFPP.SectionFourPlaneOrthogonalRelations
import ClassicalFPP.SectionFourPlaneDiscreteRationalCompact

/-! The invariant pairing of the extremal plane coefficients. -/

noncomputable section

open Matrix
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix

/-- The two extremal circle lines are paired by their opposite circle
weights. The oriented coefficient matrix preserves this bilinear form. -/
theorem planeOrthogonalExtremalCoefficient_preserves_opposite (u v : Bool) :
    ∑ t : Bool,
      ((M).det * planeOrthogonalPowerCoefficient 2 t u) *
        ((M).det * planeOrthogonalPowerCoefficient 2 (!t) v) =
      if u = !v then (1 : O) else 0 := by
  let a := (M) 0 0
  let b := (M) 0 1
  let c := (M) 1 0
  let d := (M) 1 1
  have hdet (i j : Fin 2) := planeOrthogonalGenericMatrix_det_power 2 (by decide) i j
  have ha : (M).det * ((M) 0 0) ^ 2 = a ^ 2 := by simpa using hdet 0 0
  have hb : (M).det * ((M) 0 1) ^ 2 = -(b ^ 2) := by
    simpa only [if_neg (show (0 : Fin 2) ≠ 1 by decide)] using hdet 0 1
  have hc : (M).det * ((M) 1 0) ^ 2 = -(c ^ 2) := by
    simpa only [if_neg (show (1 : Fin 2) ≠ 0 by decide)] using hdet 1 0
  have hd : (M).det * ((M) 1 1) ^ 2 = d ^ 2 := by simpa using hdet 1 1
  have hac : a ^ 2 * c ^ 2 = 0 := by
    rw [← mul_pow, show a * c = 0 from planeOrthogonalGenericMatrix_column_product 0]
    simp
  have hbd : b ^ 2 * d ^ 2 = 0 := by
    rw [← mul_pow, show b * d = 0 from planeOrthogonalGenericMatrix_column_product 1]
    simp
  have hsum : a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 = 1 := by
    have h₁ : a * d + b * c = 1 := planeOrthogonalGenericMatrix_opposite_sum
    have h₂ : a * b = 0 := planeOrthogonalGenericMatrix_row_product 0
    calc
      a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 =
          (a * d + b * c) ^ 2 - 2 * c * d * (a * b) := by ring
      _ = 1 := by rw [h₁, h₂, mul_zero, sub_zero, one_pow]
  rw [Fintype.sum_bool]
  cases u <;> cases v <;>
    simp only [planeOrthogonalPowerCoefficient, Bool.false_eq_true, Bool.true_eq_false, if_false,
      if_true, Bool.not_false, Bool.not_true, ha, hb, hc, hd, neg_mul, mul_neg, neg_neg]
  · rw [mul_comm (d ^ 2) (b ^ 2), hbd, neg_zero, add_zero]
  · simpa only [add_comm, mul_comm (d ^ 2) (a ^ 2)] using hsum
  · simpa only [mul_comm (c ^ 2) (b ^ 2)] using hsum
  · rw [mul_comm (c ^ 2) (a ^ 2), hac, neg_zero, add_zero]

/-- The tensor of the opposite-weight pairings is preserved after
adjoining a line character whose square is one. -/
theorem planeOrthogonalExtremalTensorCoefficient_preserves_opposite
    {I B : Type*} [Fintype I] [CommRing B] [Algebra ℂ B]
    (f : I → O →ₐ[ℂ] B) (χ : B) (hχ : χ * χ = 1) (u v : I → Bool) :
    let C (t r : I → Bool) :=
      χ * ∏ i, f i ((M).det * planeOrthogonalPowerCoefficient 2 (t i) (r i))
    ∑ t : I → Bool, C t u * C (fun i ↦ !t i) v =
      if u = (fun i ↦ !v i) then 1 else 0 := by
  classical
  intro C
  let G (i : I) (t r : Bool) := f i ((M).det * planeOrthogonalPowerCoefficient 2 t r)
  have h (t : I → Bool) :
      C t u * C (fun i ↦ !t i) v = ∏ i : I, G i (t i) (u i) * G i (!t i) (v i) := by
    change (χ * ∏ i, G i (t i) (u i)) * (χ * ∏ i, G i (!t i) (v i)) = _
    rw [Finset.prod_mul_distrib, mul_mul_mul_comm, hχ, one_mul]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (i : I) (t : Bool) ↦ G i t (u i) * G i (!t) (v i))]
  have hp (i : I) : (∑ t : Bool, G i t (u i) * G i (!t) (v i)) =
      if u i = !v i then 1 else 0 := by
    change (∑ t : Bool, f i _ * f i _) = _
    simp_rw [← map_mul, ← map_sum]
    rw [planeOrthogonalExtremalCoefficient_preserves_opposite]
    split_ifs <;> simp only [map_one, map_zero]
  simp_rw [hp]
  by_cases he : u = fun i ↦ !v i
  · subst u
    simp
  · rw [if_neg he]
    have hi : ∃ i, u i ≠ !v i := by
      by_contra! H
      exact he (funext H)
    obtain ⟨i, hi⟩ := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

end ClassicalFPP.SectionFour.RealPlane

