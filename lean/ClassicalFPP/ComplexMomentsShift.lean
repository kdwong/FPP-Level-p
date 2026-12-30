import ClassicalFPP.ComplexMomentsRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Shift identities in each exponent, including exponent zero. -/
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

private theorem falling_shift (y : ℂ) (p : ℕ) :
    (y+1-p) * falling (y+1) p = (y+1) * falling y p := by
  induction p with
  | zero => simp [falling]
  | succ p ih =>
    simp only [falling,prod_range_succ,Nat.cast_succ] at ih ⊢
    linear_combination (y-p) * ih

private theorem rising_shift (a : ℝ) (y : ℂ) (q : ℕ) :
    (y+1+a+q) * rising a y q = (y+1+a) * rising a (y+1) q := by
  induction q with
  | zero => simp [rising]
  | succ q ih =>
    simp only [rising,prod_range_succ,Nat.cast_succ,Complex.ofReal_add,
      Complex.ofReal_one] at ih ⊢
    linear_combination (y+1+a+q+1) * ih

private theorem one_shift (ha : 0 ≤ a) (n p q : ℕ) :
    ((n:ℂ)-p) * (n+a+q) * (falling n p / rising a n q) =
      (n:ℂ) * (n+a) * (falling (↑(n-1) : ℂ) p / rising a (↑(n-1) : ℂ) q) := by
  cases n with
  | zero =>
    cases p with
    | zero => simp
    | succ p => rw [falling_zero (Nat.succ_pos p)]; simp
  | succ n =>
    have hn := rising_ne (regular_index ha n) q
    have hs := rising_ne (regular_index ha (n+1)) q
    rw [Nat.succ_sub_one,Nat.cast_succ]
    rw [Nat.cast_succ] at hs
    rw [← mul_div_assoc,← mul_div_assoc,div_eq_div_iff hs hn]
    calc
      _ = (((n:ℂ)+1-p)*falling (n+1) p) *
          (((n:ℂ)+1+a+q)*rising a n q) := by ring
      _ = _ := by rw [falling_shift,rising_shift]; ring

private theorem quotient_parts (a : ℝ) (p q : ℕ) (x y : ℂ) :
    quotient a p q x y =
      (falling y p / rising a y q) * (falling x q / rising a x p) := by
  unfold quotient
  simp only [div_eq_mul_inv]
  ring

theorem shift_second (ha : 0 ≤ a) (m n p q : ℕ) :
    ((n:ℂ)-p) * (n+a+q) * quotient a p q m n =
      (n:ℂ) * (n+a) * quotient a p q m (↑(n-1) : ℂ) := by
  rw [quotient_parts,quotient_parts,← mul_assoc,one_shift ha,mul_assoc]

theorem shift_first (ha : 0 ≤ a) (m n p q : ℕ) :
    ((m:ℂ)-q) * (m+a+p) * quotient a p q m n =
      (m:ℂ) * (m+a) * quotient a p q (↑(m-1) : ℂ) n := by
  rw [quotient_swap,quotient_swap a p q (↑(m-1) : ℂ)]
  exact shift_second ha n m q p

end ClassicalFPP.ComplexMoments
