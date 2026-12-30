import SharedGK.Modules.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cyclicity for the triangular action on diagonal coefficients. -/

noncomputable section
open scoped Classical
open Finset
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionNine.Triangular

variable {n : ℕ} (a : Fin n → ℝ) (s : ℝ)

/-- The diagonal operator with entries $a_i$ and constant entries $-s$
strictly below the diagonal. -/
def step (x : Fin n → ℂ) (i : Fin n) : ℂ :=
  a i * x i - s * ∑ j ∈ Iio i, x j

variable (U : Submodule ℂ (Fin n → ℂ)) (ha : Antitone a) (hs : 0 < s)
  (hone : (fun _ ↦ (1 : ℂ)) ∈ U) (hstep : ∀ x ∈ U, step a s x ∈ U)

include ha hs hone hstep in
/-- At each successive index a real column in the cyclic space is zero
at all preceding indices and strictly positive from this index onwards. -/
theorem positive_tail (k : ℕ) (hk : k ≤ n) :
    ∃ x : Fin n → ℝ, (fun i ↦ (x i : ℂ)) ∈ U ∧
      (∀ i, i.val < k → x i = 0) ∧ ∀ i, k ≤ i.val → 0 < x i := by
  induction k with
  | zero =>
    exact ⟨fun _ ↦ 1, by simpa only [Complex.ofReal_one] using hone,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ _ ↦ zero_lt_one⟩
  | succ k ih =>
    obtain ⟨x,hx,hz,hp⟩ := ih (by omega)
    let j : Fin n := ⟨k,hk⟩
    let y (i : Fin n) := (a j - a i) * x i + s * ∑ r ∈ Iio i, x r
    refine ⟨y, ?_, ?_, ?_⟩
    · have he : (fun i ↦ (y i : ℂ)) =
          (a j : ℂ) • (fun i ↦ (x i : ℂ)) - step a s (fun i ↦ (x i : ℂ)) := by
        ext1 i
        simp only [y, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
          Complex.ofReal_sum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, step]
        ring
      rw [he]
      exact U.sub_mem (U.smul_mem _ hx) (hstep _ hx)
    · intro i hi
      have ht : ∑ r ∈ Iio i, x r = 0 := by
        apply sum_eq_zero
        intro r hr
        exact hz r (lt_of_lt_of_le (Fin.lt_def.mp (mem_Iio.mp hr)) (Nat.le_of_lt_succ hi))
      dsimp only [y]
      rw [ht,mul_zero,add_zero]
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with h|h
      · rw [show i = j from Fin.ext h,sub_self,zero_mul]
      · rw [hz i h,mul_zero]
    · intro i hi
      have hji : j < i := hi
      have hsum : 0 < ∑ r ∈ Iio i, x r := by
        apply sum_pos'
        · intro r _
          rcases lt_or_ge r.val k with h|h
          · exact le_of_eq (hz r h).symm
          · exact (hp r h).le
        · exact ⟨j,mem_Iio.mpr hji,hp j le_rfl⟩
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr (ha hji.le)) (hp i (by omega)).le) (mul_pos hs hsum)

include ha hs hone hstep in
/-- The constant vector is cyclic, even when some of the diagonal
entries coincide. -/
theorem all_mem (x : Fin n → ℂ) : x ∈ U := by
  suffices h : ∀ t k : ℕ, n ≤ k + t → ∀ y : Fin n → ℂ,
      (∀ i, i.val < k → y i = 0) → y ∈ U from h n 0 (by omega) x (fun _ h ↦ by omega)
  intro t
  induction t with
  | zero =>
    intro k hk y hy
    rw [show y = 0 by exact funext fun i ↦ hy i (by omega)]
    exact U.zero_mem
  | succ t ih =>
    intro k hk y hy
    by_cases h : k < n
    · let i : Fin n := ⟨k,h⟩
      obtain ⟨r,hr,hz,hp⟩ := positive_tail a s U ha hs hone hstep k h.le
      have hn : (r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp i le_rfl).ne'
      let z := (y i / (r i : ℂ)) • (fun j ↦ (r j : ℂ))
      have hm : y - z ∈ U := by
        apply ih (k+1) (by omega)
        intro j hj
        change y j - (y i / (r i : ℂ)) * (r j : ℂ) = 0
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with he|hl
        · rw [show j = i from Fin.ext he, div_mul_cancel₀ _ hn,sub_self]
        · rw [hy j hl,hz j hl,Complex.ofReal_zero,mul_zero,sub_self]
      exact (U.sub_mem_iff_left (show z ∈ U from U.smul_mem _ hr)).mp hm
    · exact ih k (by omega) y hy

end ClassicalFPP.SectionNine.Triangular
