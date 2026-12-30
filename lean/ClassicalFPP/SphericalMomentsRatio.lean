import ClassicalFPP.SphericalMomentsValue
import Mathlib.Tactic.FieldSimp

/-! Rational solutions to the compact Casimir recurrence. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open Finset Polynomial

/-- The ratio of the falling and rising factorials. -/
def ratio (d : ℝ) (k : ℕ) (x : ℂ) : ℂ :=
  ∏ j ∈ range k, (x-j) / (x+d+j)

/-- The positive Laplacian eigenvalue of degree `k` on the sphere. -/
def eigen (d : ℝ) (k : ℕ) : ℂ := k * ((k : ℂ) + d - 1)

variable {d : ℝ} {x : ℂ}

/-- The possible poles are at `-d-j` for nonnegative integers `j`. -/
def Regular (d : ℝ) (x : ℂ) : Prop := ∀ j : ℕ, x + d + j ≠ 0

theorem regular_real {t : ℝ} (ht : 0 < t + d) : Regular d (t : ℂ) := by
  intro j
  have h : 0 < t + d + j := by positivity
  exact_mod_cast h.ne'

theorem regular_nat (hd : 0 < d) (m : ℕ) : Regular d (m : ℂ) := by
  simpa using regular_real (d := d) (t := m) (by positivity)

theorem ratio_succ (d : ℝ) (k : ℕ) (x : ℂ) :
    ratio d (k+1) x = ratio d k x * ((x-k) / (x+d+k)) :=
  prod_range_succ _ _

theorem ratio_zero {m k : ℕ} (h : m < k) : ratio d k m = 0 := by
  exact prod_eq_zero (mem_range.mpr h) (by simp)

theorem ratio_diagonal (hd : 0 < d) (k : ℕ) : ratio d k k ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j hj ↦ div_ne_zero ?_ (regular_nat hd k j)
  exact sub_ne_zero.mpr (by exact_mod_cast (mem_range.mp hj).ne')

theorem ratio_value (hd : 0 < d) (hx : Regular d x) (k : ℕ) :
    HasValue x (fun m ↦ ratio d k m) (ratio d k x) := by
  induction k with
  | zero => simpa [ratio] using HasValue.const x 1
  | succ k ih =>
    have h : HasValue x (fun m ↦ ((m : ℂ)-k)/(m+d+k)) ((x-k)/(x+d+k)) := by
      refine ⟨X-C (k : ℂ),X+C (d : ℂ)+C (k : ℂ),?_,fun m ↦ ?_,?_⟩
      · simpa using hx k
      · simp only [eval_add,eval_sub,eval_C,eval_X]
        exact div_mul_cancel₀ _ (regular_nat hd m k)
      · simp only [eval_add,eval_sub,eval_C,eval_X]
        exact div_mul_cancel₀ _ (hx k)
    simpa only [ratio_succ] using ih.mul h

private theorem ratio_step (hd : 0 < d) (m k : ℕ) :
    ((m : ℂ)+1-k) * (m+d+k) * ratio d k (m+1) =
      ((m : ℂ)+1) * (m+d) * ratio d k m := by
  induction k with
  | zero => simp [ratio]
  | succ k ih =>
    have h := regular_nat hd m k
    have h' := regular_nat hd (m+1) k
    rw [Nat.cast_add,Nat.cast_one] at h'
    rw [ratio_succ,ratio_succ,Nat.cast_add,Nat.cast_one]
    calc
      _ = (((m : ℂ)+1-k) * (m+d+k) * ratio d k (m+1)) *
          (((m : ℂ)-k)/(m+d+k)) := by
        field_simp
        <;> ring
      _ = _ := by rw [ih,mul_assoc]

theorem ratio_recurrence (hd : 0 < d) (k m : ℕ) :
    eigen d k * ratio d k m =
      eigen d m * (ratio d k m - ratio d k ((m-1 : ℕ) : ℂ)) := by
  cases m with
  | zero =>
    by_cases hk : k = 0
    · simp [hk,eigen]
    rw [ratio_zero (Nat.pos_of_ne_zero hk)]
    simp
  | succ m =>
    rw [Nat.succ_sub_one,Nat.cast_succ]
    unfold eigen
    rw [Nat.cast_succ]
    linear_combination -ratio_step hd m k

end ClassicalFPP.SphericalMoments
