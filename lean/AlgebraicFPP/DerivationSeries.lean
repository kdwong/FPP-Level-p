import SharedGK.Modules.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The exponential of a derivation on regular functions, evaluated at
a character. Multiplicativity follows from the iterated Leibniz formula. -/

noncomputable section
open Module Finset
open scoped TensorProduct Nat
namespace ClassicalFPP.DerivationSeries
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {A : Type*} [CommRing A] [Algebra ℝ A] (D : Derivation ℝ A A)
local notation "T" => D.toLinearMap

/-- The iterated Leibniz formula. -/
theorem pow_mul (n : ℕ) (a b : A) :
    (T ^ n) (a*b) =
      ∑ k ∈ range (n+1), n.choose k • ((T ^ k) a * (T ^ (n-k)) b) := by
  let U := (T).rTensor A
  let V := (T).lTensor A
  let m := LinearMap.mul' ℝ A
  have h : Commute U V := by
    change U.comp V = V.comp U
    apply TensorProduct.ext'
    intro x y
    simp [U,V]
  have hm : ∀ x, T (m x) = m ((U+V) x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add (U+V),map_add]
    | tmul x y =>
      simp [U,V,m,D.leibniz, mul_comm,add_comm]
  have hn (x) : (T ^ n) (m x) = m (((U+V) ^ n) x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,ih,hm]
  change (T ^ n) (m (a ⊗ₜ[ℝ] b)) = _
  rw [hn,h.add_pow,LinearMap.sum_apply,map_sum]
  apply sum_congr rfl
  intro k _
  rw [← (Nat.cast_commute (n.choose k) ((U ^ k) * (V ^ (n-k)))).eq, ← nsmul_eq_mul,
    LinearMap.smul_apply, map_nsmul]
  simp [U,V,m,LinearMap.rTensor_pow,LinearMap.lTensor_pow,End.mul_apply]

variable (p : A →ₐ[ℝ] ℝ)

def term (t : ℝ) (a : A) (n : ℕ) := (t^n / n !) * p ((T ^ n) a)

def value (t : ℝ) (a : A) := ∑' n, term D p t a n

private theorem fact (t : ℝ) {n k : ℕ} (hk : k ≤ n) :
    t^n / (n ! : ℝ) * (n.choose k : ℝ) =
      (t^k / (k ! : ℝ)) * (t^(n-k) / ((n-k)! : ℝ)) := by
  have h : (n.choose k : ℝ) * (k ! : ℝ) * ((n-k)! : ℝ) = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have he : t^k * t^(n-k) = t^n := by rw [← pow_add,Nat.add_sub_of_le hk]
  field_simp
  linear_combination t^n * h - (n ! : ℝ) * he

theorem term_mul (t : ℝ) (a b : A) (n : ℕ) :
    term D p t (a*b) n =
      ∑ k ∈ range (n+1), term D p t a k * term D p t b (n-k) := by
  unfold term
  rw [pow_mul,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_nsmul, nsmul_eq_mul, map_mul, ← mul_assoc, fact t (Nat.le_of_lt_succ (mem_range.mp hk))]
  ring

theorem value_mul (t : ℝ) (a b : A) (ha : Summable (term D p t a))
    (hb : Summable (term D p t b)) :
    value D p t (a*b) = value D p t a * value D p t b := by
  unfold value
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha.norm hb.norm]
  exact tsum_congr (term_mul D p t a b)

end ClassicalFPP.DerivationSeries
