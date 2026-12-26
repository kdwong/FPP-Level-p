import ClassicalFPP.InvolutiveRootHalfSum
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The parity calculation for the compensating root character on a
coordinate sign: four occurrences per paired plane give an even number
of negative characters in every choice of one root from each theta pair. -/

noncomputable section
open scoped Classical BigOperators

set_option autoImplicit false

namespace ClassicalFPP

variable {R : Type*} [Fintype R] [LinearOrder R]

theorem involutivePairChoice_negative_card
    (theta : Equiv.Perm R) (S : Set R)
    (htheta : Function.Involutive theta) (hS : ∀ x, x ∈ S ↔ theta x ∈ S)
    (w : R → ℂ) (hw : ∀ x, w (theta x) = w x) (m : ℕ)
    (hcount : ((involutiveNonfixed theta S).filter (fun x ↦ w x = -1)).card = 2 * m) :
    ((involutivePairChoice theta S).filter (fun x ↦ w x = -1)).card = m := by
  have h := involutivePairChoice_half_sum theta S htheta hS
    (fun x ↦ if w x = -1 then (1 : ℕ) else 0)
    (fun x ↦ by rw [hw])
  have hsum (t : Finset R) :
      (∑ x ∈ t, if w x = -1 then (1 : ℕ) else 0) =
        (t.filter (fun x ↦ w x = -1)).card := by
    exact (Finset.card_filter (fun x ↦ w x = -1) t).symm
  rw [hsum, hsum, hcount] at h
  omega

/-- If a coordinate sign is negative on four radical roots per paired
plane, its value on the compensating half-root character is one. -/
theorem involutivePairChoice_sign_product_one
    (theta : Equiv.Perm R) (S : Set R)
    (htheta : Function.Involutive theta) (hS : ∀ x, x ∈ S ↔ theta x ∈ S)
    (w : R → ℂ) (hw : ∀ x, w (theta x) = w x)
    (hsquare : ∀ x ∈ involutivePairChoice theta S, w x ^ 2 = 1) (s : ℕ)
    (hcount : ((involutiveNonfixed theta S).filter (fun x ↦ w x = -1)).card = 4 * s) :
    ∏ x ∈ involutivePairChoice theta S, w x = 1 := by
  have hc := involutivePairChoice_negative_card theta S htheta hS w hw (2 * s)
    (hcount.trans (by omega))
  have hv (x : R) (hx : x ∈ involutivePairChoice theta S) :
      w x = if w x = -1 then -1 else 1 := by
    rcases sq_eq_one_iff.mp (hsquare x hx) with h | h
    · simp [h]
    · simp [h]
  calc
    ∏ x ∈ involutivePairChoice theta S, w x =
        ∏ x ∈ involutivePairChoice theta S, if w x = -1 then (-1 : ℂ) else 1 :=
      Finset.prod_congr rfl hv
    _ = (-1 : ℂ) ^ ((involutivePairChoice theta S).filter (fun x ↦ w x = -1)).card := by
      simp [Finset.prod_ite]
    _ = 1 := by rw [hc, pow_mul]; norm_num

end ClassicalFPP
