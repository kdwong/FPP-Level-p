import AlgebraicFPP.InvariantWeightSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! A half-turn acting on a homogeneous invariant polynomial. -/
noncomputable section
open scoped Classical TensorProduct Real
set_option autoImplicit false
set_option maxHeartbeats 540000
namespace ClassicalFPP.ABPTV
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {n : ℕ}
  {f : Module.Dual ℂ (Sym[ℂ]^n g)} {X : g}

/-- Infinitesimal invariance suffices to exchange two arguments whose
sum is fixed and whose difference is reversed by a half-turn. -/
theorem InvariantAt.half_turn (hf : InvariantAt f X) (x y : g)
    (hs : ⁅X,x+y⁆ = 0) (hd : ⁅X,⁅X,x-y⁆⁆ = -(x-y)) :
    diagonalValue f y = diagonalValue f x := by
  let z := x-y
  have hz : ⁅X,⁅X,z⁆⁆ = -z := hd
  let v : Fin 3 → g := ![(1/2 : ℂ) • (x+y), (1/4 : ℂ) • (z - Complex.I • ⁅X,z⁆),
    (1/4 : ℂ) • (z + Complex.I • ⁅X,z⁆)]
  let a : Fin 3 → ℂ := ![0,Complex.I,-Complex.I]
  have he (i : Fin 3) : ⁅X,v i⁆ = a i • v i := by
    fin_cases i
    · change ⁅X,(1/2 : ℂ) • (x+y)⁆ = (0 : ℂ) • _
      rw [lie_smul,hs,smul_zero,zero_smul]
    · have h : ⁅X,z - Complex.I • ⁅X,z⁆⁆ = Complex.I • (z - Complex.I • ⁅X,z⁆) := by
        rw [lie_sub,lie_smul,hz,smul_neg,sub_neg_eq_add,smul_sub Complex.I z,smul_smul,
          Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,add_comm]
      exact (lie_smul (1/4 : ℂ) X _).trans ((congrArg ((1/4 : ℂ) • ·) h).trans
        (smul_comm _ _ _))
    · have h : ⁅X,z + Complex.I • ⁅X,z⁆⁆ = (-Complex.I) • (z + Complex.I • ⁅X,z⁆) := by
        rw [lie_add,lie_smul,hz,smul_neg,neg_smul,smul_add,smul_smul,
          Complex.I_mul_I,neg_one_smul]
        abel
      exact (lie_smul (1/4 : ℂ) X _).trans ((congrArg ((1/4 : ℂ) • ·) h).trans
        (smul_comm _ _ _))
  have hx : ∑ i, v i = x := by
    simp only [Fin.sum_univ_succ,v,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero,z]
    module
  have hy : ∑ i, Complex.exp ((π : ℂ) * a i) • v i = y := by
    simp only [Fin.sum_univ_succ,v,a,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero,z,mul_zero,mul_neg,
      Complex.exp_zero,one_smul,Complex.exp_pi_mul_I,Complex.exp_neg_pi_mul_I,neg_one_smul]
    module
  simpa only [hx,hy] using hf.diagonal_exp v a he π

end ClassicalFPP.ABPTV
