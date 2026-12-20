import ClassicalFPP.SectionFourPlaneDiscreteRationalCompact

/-! Universal orthogonal-plane coefficient identities used in the
discrete-series Lie covariance and compact differential calculations. -/

noncomputable section

open Matrix Langlands.ClassicalAndExceptionalGroups

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix

theorem planeOrthogonalGenericMatrix_opposite_sum :
    (M) 0 0 * (M) 1 1 + (M) 0 1 * (M) 1 0 = 1 := by
  have hJ : planeOrthogonalIsotropicForm.map (algebraMap ℂ O) =
      !![(0 : O), 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact map_zero (algebraMap ℂ O)
    · exact map_one (algebraMap ℂ O)
    · exact map_one (algebraMap ℂ O)
    · exact map_zero (algebraMap ℂ O)
  have h := bilinearStabilizerGenericMatrix_preserves planeOrthogonalIsotropicForm
  change (M) * planeOrthogonalIsotropicForm.map (algebraMap ℂ O) * (M).transpose =
    planeOrthogonalIsotropicForm.map (algebraMap ℂ O) at h
  rw [hJ] at h
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) O ↦ A 0 1) h
  simpa [Matrix.mul_apply, Fin.sum_univ_two, add_comm] using he

theorem planeOrthogonalGenericMatrix_column_product (j : Fin 2) :
    (M) 0 j * (M) 1 j = 0 := by
  have h := planeOrthogonalGenericMatrix_opposite_sum
  have h₀ := planeOrthogonalGenericMatrix_row_product 0
  have h₁ := planeOrthogonalGenericMatrix_row_product 1
  fin_cases j
  · change (M) 0 0 * (M) 1 0 = 0
    linear_combination -((M) 0 0 * (M) 1 0) * h +
      ((M) 0 0) ^ 2 * h₁ + ((M) 1 0) ^ 2 * h₀
  · change (M) 0 1 * (M) 1 1 = 0
    linear_combination -((M) 0 1 * (M) 1 1) * h +
      ((M) 1 1) ^ 2 * h₀ + ((M) 0 1) ^ 2 * h₁

theorem planeOrthogonalGenericMatrix_branch (i j : Fin 2) :
    ((M) i j * (M) i.rev j.rev) * (M) i j = (M) i j := by
  have h := planeOrthogonalGenericMatrix_opposite_sum
  have h₀ := planeOrthogonalGenericMatrix_row_product 0
  have h₁ := planeOrthogonalGenericMatrix_row_product 1
  have hrev₀ : (0 : Fin 2).rev = 1 := by decide
  have hrev₁ : (1 : Fin 2).rev = 0 := by decide
  fin_cases i <;> fin_cases j
  · change ((M) 0 0 * (M) (0 : Fin 2).rev (0 : Fin 2).rev) * (M) 0 0 = (M) 0 0
    rw [hrev₀]
    linear_combination (M) 0 0 * h - (M) 1 0 * h₀
  · change ((M) 0 1 * (M) (0 : Fin 2).rev (1 : Fin 2).rev) * (M) 0 1 = (M) 0 1
    rw [hrev₀, hrev₁]
    linear_combination (M) 0 1 * h - (M) 1 1 * h₀
  · change ((M) 1 0 * (M) (1 : Fin 2).rev (0 : Fin 2).rev) * (M) 1 0 = (M) 1 0
    rw [hrev₁, hrev₀]
    linear_combination (M) 1 0 * h - (M) 0 0 * h₁
  · change ((M) 1 1 * (M) (1 : Fin 2).rev (1 : Fin 2).rev) * (M) 1 1 = (M) 1 1
    rw [hrev₁]
    linear_combination (M) 1 1 * h - (M) 0 1 * h₁

private theorem branch_mul_positive_power
    {R : Type*} [CommSemiring R] (x y : R) (hxy : (x * y) * x = x)
    (r : ℕ) (hr : 0 < r) : (x * y) * x ^ r = x ^ r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  calc
    (x * y) * x ^ (n + 1) = ((x * y) * x) * x ^ n := by ring
    _ = x ^ (n + 1) := by rw [hxy]; ring

/-- Opposite entries are inverses on the support of every positive
power of an entry. -/
theorem planeOrthogonalGenericMatrix_partner_power
    (r : ℕ) (hr : 0 < r) (i j : Fin 2) :
    ((M) i.rev j.rev) ^ 2 * ((M) i j) ^ (r + 2) = ((M) i j) ^ r := by
  have h := branch_mul_positive_power ((M) i j) ((M) i.rev j.rev)
    (planeOrthogonalGenericMatrix_branch i j) r hr
  calc
    ((M) i.rev j.rev) ^ 2 * ((M) i j) ^ (r + 2) =
        ((M) i j * (M) i.rev j.rev) *
          (((M) i j * (M) i.rev j.rev) * ((M) i j) ^ r) := by
      rw [pow_add]
      ring
    _ = ((M) i j) ^ r := by rw [h, h]

/-- Mixed positive powers vanish whenever the underlying entries have
zero product. -/
theorem planeOrthogonal_mixed_powers (x y : O) (hxy : x * y = 0)
    (r t : ℕ) (hr : 0 < r) (ht : 0 < t) : x ^ r * y ^ t = 0 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  calc
    x ^ (a + 1) * y ^ (b + 1) = x ^ a * y ^ b * (x * y) := by ring
    _ = 0 := by rw [hxy, mul_zero]

theorem planeOrthogonalGenericMatrix_det_power
    (r : ℕ) (hr : 0 < r) (i j : Fin 2) :
    (M).det * ((M) i j) ^ r =
      if i = j then ((M) i j) ^ r else -((M) i j) ^ r := by
  have hbranch (i j : Fin 2) := branch_mul_positive_power
    ((M) i j) ((M) i.rev j.rev) (planeOrthogonalGenericMatrix_branch i j) r hr
  have hrow₀ := planeOrthogonalGenericMatrix_row_product 0
  have hrow₁ := planeOrthogonalGenericMatrix_row_product 1
  have hz₀ : ((M) 0 1 * (M) 1 0) * ((M) 0 0) ^ r = 0 := by
    have h := planeOrthogonal_mixed_powers ((M) 0 0) ((M) 0 1) hrow₀ r 1 hr (by omega)
    linear_combination (M) 1 0 * h
  have hz₁ : ((M) 0 0 * (M) 1 1) * ((M) 0 1) ^ r = 0 := by
    have h := planeOrthogonal_mixed_powers ((M) 0 1) ((M) 0 0)
      (by simpa only [mul_comm] using hrow₀) r 1 hr (by omega)
    linear_combination (M) 1 1 * h
  have hz₂ : ((M) 0 0 * (M) 1 1) * ((M) 1 0) ^ r = 0 := by
    have h := planeOrthogonal_mixed_powers ((M) 1 0) ((M) 1 1) hrow₁ r 1 hr (by omega)
    linear_combination (M) 0 0 * h
  have hz₃ : ((M) 0 1 * (M) 1 0) * ((M) 1 1) ^ r = 0 := by
    have h := planeOrthogonal_mixed_powers ((M) 1 1) ((M) 1 0)
      (by simpa only [mul_comm] using hrow₁) r 1 hr (by omega)
    linear_combination (M) 0 1 * h
  have hrev₀ : (0 : Fin 2).rev = 1 := by decide
  have hrev₁ : (1 : Fin 2).rev = 0 := by decide
  have hb₀ := hbranch 0 0
  have hb₁ := hbranch 0 1
  have hb₂ := hbranch 1 0
  have hb₃ := hbranch 1 1
  rw [hrev₀] at hb₀
  rw [hrev₀, hrev₁] at hb₁
  rw [hrev₁, hrev₀] at hb₂
  rw [hrev₁] at hb₃
  fin_cases i <;> fin_cases j
  · change (M).det * (M) 0 0 ^ r = (M) 0 0 ^ r
    rw [Matrix.det_fin_two]
    linear_combination hb₀ - hz₀
  · change (M).det * (M) 0 1 ^ r = -((M) 0 1 ^ r)
    rw [Matrix.det_fin_two]
    linear_combination hz₁ - hb₁
  · change (M).det * (M) 1 0 ^ r = -((M) 1 0 ^ r)
    rw [Matrix.det_fin_two]
    linear_combination hz₂ - hb₂
  · change (M).det * (M) 1 1 ^ r = (M) 1 1 ^ r
    rw [Matrix.det_fin_two]
    linear_combination hb₃ - hz₃

end ClassicalFPP.SectionFour.RealPlane
