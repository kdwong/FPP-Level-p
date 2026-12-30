import AlgebraicFPP.SphericalShift
import Mathlib.Tactic.LinearCombination

/-! Exchange of a pair of adjacent exponents in normalized induction. -/

noncomputable section
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ClassicalFPP.SectionNine
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

open Descent

/-- Exponent of the polar weight at the simple interchange. -/
def polarExponent (d : ℝ) (ν : I → ℝ) (σ : S) (i : Fin n) : ℝ :=
  (ν (σ i.succ) - ν (σ i.castSucc) - d) / 2

theorem polarExponent_regular {d : ℝ} {ν : I → ℝ} {σ : S} {i : Fin n}
    (hd : 0 < d) (hν : Antitone ν) (hi : Falls σ i) :
    0 < polarExponent d ν σ i + d := by
  unfold polarExponent
  linarith [hν (show σ i.succ ≤ σ i.castSucc from hi.le)]

private theorem support_pair (i : Fin n) (f : I → ℂ)
    (h : ∀ j, j ≠ i.castSucc → j ≠ i.succ → f j = 0) :
    ∑ j, f j = f i.castSucc + f i.succ := by
  have hn : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have e (j : I) : f j = (if j = i.castSucc then f i.castSucc else 0) +
      (if j = i.succ then f i.succ else 0) := by
    by_cases h₁ : j = i.castSucc
    · simp [h₁,hn]
    by_cases h₂ : j = i.succ
    · simp [h₂,hn.symm]
    simp only [h j h₁ h₂,if_neg h₁,if_neg h₂,add_zero]
  rw [Finset.sum_congr rfl (fun j _ ↦ e j),Finset.sum_add_distrib]
  simp

/-- Only the two active diagonal traces change. Their sum is fixed.
The difference of the inducing characters is the divergence plus
the polar exponent times the logarithmic derivative of the weight. -/
theorem normalizedExponent_exchange (d : ℝ) (ν : I → ℝ) (σ : S) (i : Fin n)
    (a b : I → ℂ) (hs : ∀ j, j ≠ i.castSucc → j ≠ i.succ → b j = a j)
    (ht : b i.castSucc + b i.succ = a i.castSucc + a i.succ) :
    normalizedExponent d ν (exchange σ i) b = normalizedExponent d ν σ a +
      d * (b i.castSucc - b i.succ) +
      (polarExponent d ν σ i : ℂ) * (2 * (a i.castSucc - b i.succ)) := by
  rw [add_assoc,← sub_eq_iff_eq_add']
  unfold normalizedExponent
  rw [← Finset.sum_sub_distrib,support_pair i]
  · simp only [exchange,adjacent,Equiv.trans_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_right,Fin.val_castSucc,Fin.val_succ,polarExponent]
    push_cast
    rw [show a i.succ = b i.castSucc + b i.succ - a i.castSucc from by rw [ht]; ring]
    ring
  · intro j hj hk
    simp only [exchange,adjacent,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hj hk,
      hs j hj hk,sub_self]

end ClassicalFPP.SectionNine
