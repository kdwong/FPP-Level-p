import ClassicalFPP.ShiftedAlternantDegree

/-! Sign change of one variable of a polynomial. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2100

variable {ι : Type} [DecidableEq ι] (j : ι)

/-- Change only the sign of the $j$-th coordinate. -/
def reflect {R : Type} [Neg R] (x : ι → R) (i : ι) : R :=
  if i = j then - x i else x i

def signChange : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  bind₁ (reflect j X)

theorem eval_signChange (x : ι → ℂ) (F : MvPolynomial ι ℂ) :
    eval x (signChange j F) = eval (reflect j x) F := by
  change aeval x (bind₁ (reflect j X) F) = aeval (reflect j x) F
  rw [aeval_bind₁]
  have h : (fun i ↦ aeval x (reflect j (X : ι → MvPolynomial ι ℂ) i)) =
      reflect j x := by
    funext i
    by_cases hi : i = j <;> simp [reflect,hi]
  rw [h]

theorem signChange_monomial (d : ι →₀ ℕ) (r : ℂ) :
    signChange j (monomial d r) = C ((-1:ℂ)^d j) * monomial d r := by
  let c (i : ι) : ℂ := if i = j then -1 else 1
  have hv (i : ι) : reflect j (X : ι → MvPolynomial ι ℂ) i = C (c i) * X i := by
    by_cases hi : i = j <;> simp [reflect,c,hi]
  have hc : ∏ i ∈ d.support, c i ^ d i = (-1:ℂ)^d j := by
    rw [Finset.prod_eq_single j]
    · simp [c]
    · exact fun i _ hi ↦ by simp [c,hi]
    intro hj
    simp [Finsupp.notMem_support_iff.mp hj]
  rw [signChange,bind₁_monomial,monomial_eq]
  simp only [hv,mul_pow,Finset.prod_mul_distrib,← map_pow,← map_prod,hc,Finsupp.prod]
  ring

theorem coeff_signChange (s : ι →₀ ℕ) (F : MvPolynomial ι ℂ) :
    coeff s (signChange j F) = (-1:ℂ)^s j * coeff s F := by
  induction F using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [signChange_monomial,coeff_C_mul,coeff_monomial]
    by_cases hd : d = s <;> simp [hd]
  | add F G h k => rw [map_add,coeff_add,h,k,coeff_add,mul_add]

theorem odd_of_end {c : ℂ} {F : MvPolynomial ι ℂ}
    (h : (C c + X j) * signChange j F = (C c - X j)*F)
    {s : ι →₀ ℕ} (hs : F.totalDegree ≤ size s) (hn : coeff s F ≠ 0) : Odd (s j) := by
  have he := top_add_eq_zero c (totalDegree_X j) h s hs
  rw [coeff_signChange] at he
  by_contra ho
  have hv := Nat.not_odd_iff_even.mp ho
  rw [hv.neg_one_pow,one_mul,← two_mul] at he
  exact (mul_ne_zero (by norm_num) hn) he

end ClassicalFPP.ShiftedAlternant
