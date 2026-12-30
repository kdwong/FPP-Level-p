import ClassicalFPP.ShiftedAlternantLine
import Mathlib.LinearAlgebra.Vandermonde

/-! The highest terms of the coefficient matrices form Vandermonde matrices. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2100

variable {r : ℕ}

/-- Degree of the $j$-th power in a row. Signed rows use odd powers. -/
def powerDegree (b : Bool) (j : Fin r) : ℕ := if b then 2*j.val + 1 else j.val

/-- The $j$-th column has as its leading term a nonzero multiple,
independent of the row index, of the indicated coordinate powers. -/
structure PowerColumns (b : Bool) (F : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) ℂ))
    (u : Fin r → ℂ) : Prop where
  degree : ∀ i j, (F i j).totalDegree ≤ powerDegree b j
  nonzero : ∀ j, u j ≠ 0
  leading : ∀ (x : Fin r → ℂ) (i j : Fin r),
    (along x (F i j)).coeff (powerDegree b j) = u j * x i ^ (powerDegree b j)

theorem det_odd_powers (x : Fin r → ℂ) (hx : ∀ i, x i ≠ 0)
    (hs : Function.Injective (fun i ↦ (x i)^2)) :
    (Matrix.of (fun i j : Fin r ↦ x i ^ (2*j.val+1))).det ≠ 0 := by
  have he : Matrix.of (fun i j : Fin r ↦ x i ^ (2*j.val+1)) =
      Matrix.of (fun i j ↦ x i * Matrix.vandermonde (fun k ↦ (x k)^2) i j) := by
    ext i j
    rw [Matrix.of_apply,Matrix.of_apply,Matrix.vandermonde_apply,pow_succ (x i) (2*j.val),
      pow_mul (x i) 2 j.val,mul_comm]
  rw [he,Matrix.det_mul_column]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i)
    (Matrix.det_vandermonde_ne_zero_iff.mpr hs)

theorem PowerColumns.det_ne_zero {b : Bool}
    {F : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) ℂ)}
    {u : Fin r → ℂ} (h : PowerColumns b F u) : F.det ≠ 0 := by
  let x (i : Fin r) : ℂ := ↑(i.val + 1 : ℕ)
  have hx (i : Fin r) : x i ≠ 0 := by
    unfold x
    exact_mod_cast (Nat.succ_ne_zero i.val)
  have hi : Function.Injective x := by
    intro i j he
    unfold x at he
    have ht : i.val+1 = j.val+1 := by exact_mod_cast he
    exact Fin.ext (by omega)
  have hs : Function.Injective (fun i ↦ (x i)^2) := by
    intro i j he
    change (x i)^2 = (x j)^2 at he
    unfold x at he
    have ht : (i.val+1)^2 = (j.val+1)^2 := by exact_mod_cast he
    apply Fin.ext
    nlinarith
  refine det_ne_zero_of_line F (along x) (powerDegree b)
    (fun i j ↦ (degree_along _ _).trans (h.degree i j)) ?_
  have he : Matrix.of (fun i j ↦ (along x (F i j)).coeff (powerDegree b j)) =
      Matrix.of (fun i j ↦ u j * (Matrix.of (fun k t ↦ x k ^ powerDegree b t)) i j) := by
    ext i j
    exact h.leading x i j
  rw [he,Matrix.det_mul_row]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ h.nonzero j) ?_
  cases b
  · change (Matrix.vandermonde x).det ≠ 0
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hi
  exact det_odd_powers x hx hs

end ClassicalFPP.ShiftedAlternant
