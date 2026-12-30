import ClassicalFPP.ComplexMomentsValue
import ClassicalFPP.SphericalMomentsRatio

/-! The two factorial quotients on a complex sphere. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ComplexMoments
open SphericalMoments

open Finset Polynomial

variable {a : ℝ} {x y : ℂ} {m n p q : ℕ}

def falling (x : ℂ) (p : ℕ) : ℂ := ∏ j ∈ range p, (x-j)

def rising (a : ℝ) (x : ℂ) (p : ℕ) : ℂ := ∏ j ∈ range p, (x + ((a+1:ℝ):ℂ) + j)

/-- The moment of bidegree $(p,q)$ up to a scalar independent of $x,y$.
The two denominators use opposite exponents to the numerators. -/
def quotient (a : ℝ) (p q : ℕ) (x y : ℂ) : ℂ :=
  falling y p / rising a x p * (falling x q / rising a y q)

theorem quotient_swap (a : ℝ) (p q : ℕ) (x y : ℂ) :
    quotient a p q x y = quotient a q p y x := mul_comm _ _

theorem falling_zero (h : n < p) : falling n p = 0 :=
  prod_eq_zero (mem_range.mpr h) (by simp)

theorem falling_diag (p : ℕ) : falling p p ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr ?_
  exact_mod_cast (mem_range.mp hi).ne'

theorem rising_ne (hx : Regular (a+1) x) (p : ℕ) : rising a x p ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ ↦ hx j

theorem regular_index (ha : 0 ≤ a) (n : ℕ) : Regular (a+1) n :=
  regular_nat (by positivity) n

theorem quotient_zero (h : n < p ∨ m < q) : quotient a p q m n = 0 := by
  rcases h with h|h <;> simp [quotient,falling_zero h]

theorem quotient_diag (ha : 0 ≤ a) (p q : ℕ) : quotient a p q q p ≠ 0 :=
  mul_ne_zero
    (div_ne_zero (falling_diag p) (rising_ne (regular_index ha q) p))
    (div_ne_zero (falling_diag q) (rising_ne (regular_index ha p) q))

private theorem eval_falling (x : ℂ) (p : ℕ) :
    HasValue x (fun m ↦ falling m p) (falling x p) := by
  induction p with
  | zero => simpa [falling] using HasValue.const x 1
  | succ p h =>
    simpa only [falling,prod_range_succ] using
      h.mul ((HasValue.parameter x).sub (HasValue.const x p))

private theorem eval_inverse (ha : 0 ≤ a) (hx : Regular (a+1) x) (p : ℕ) :
    HasValue x (fun m ↦ (rising a m p)⁻¹) (rising a x p)⁻¹ := by
  induction p with
  | zero => simpa [rising] using HasValue.const x 1
  | succ p h =>
    have he : HasValue x (fun m ↦ ((m:ℂ) + ((a+1:ℝ):ℂ) + p)⁻¹)
        (x + ((a+1:ℝ):ℂ) + p)⁻¹ := by
      refine ⟨1,X + C ((a+1:ℝ):ℂ) + C (p:ℂ),?_,fun m ↦ ?_,?_⟩
      · simpa using hx p
      · simp only [eval_add,eval_X,eval_C,eval_one]
        exact inv_mul_cancel₀ (regular_index ha m p)
      simp only [eval_add,eval_X,eval_C,eval_one]
      exact inv_mul_cancel₀ (hx p)
    simpa only [rising,prod_range_succ,mul_inv] using h.mul he

theorem quotient_value (ha : 0 ≤ a) (hx : Regular (a+1) x) (hy : Regular (a+1) y)
    (p q : ℕ) : Value x y (fun m n ↦ quotient a p q m n) (quotient a p q x y) := by
  refine ⟨fun m ↦ quotient a p q m y,fun m ↦ ?_,?_⟩
  · simpa only [quotient,div_eq_mul_inv] using
      ((eval_falling y p).mul (HasValue.const y (rising a m p)⁻¹)).mul
        ((HasValue.const y (falling m q)).mul (eval_inverse ha hy q))
  simpa only [quotient,div_eq_mul_inv] using
    ((HasValue.const x (falling y p)).mul (eval_inverse ha hx p)).mul
      ((eval_falling x q).mul (HasValue.const x (rising a y q)⁻¹))

end ClassicalFPP.ComplexMoments
