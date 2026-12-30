import SharedGK.Modules.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

noncomputable section
open MvPolynomial Module
open scoped ComplexConjugate BigOperators
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.Oscillator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {σ : Type}
local notation "P" => MvPolynomial σ ℂ
local notation "E" => Module.End ℂ (MvPolynomial σ ℂ)

/-- Creation is multiplication by a coordinate. -/
def create (i : σ) : E := (LinearMap.mul ℂ P) (X i)

/-- Annihilation is differentiation with respect to a coordinate. -/
def annihilate (i : σ) : E := (pderiv i).toLinearMap

theorem create_apply (i : σ) (p : P) : create i p = X i * p := rfl

theorem annihilate_apply (i : σ) (p : P) : annihilate i p = pderiv i p := rfl

theorem create_comm (i j : σ) : ⁅create i, create j⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]
  exact LinearMap.ext fun p ↦ mul_left_comm (X i) (X j) p

theorem annihilate_comm (i j : σ) : ⁅annihilate i, annihilate j⁆ = 0 := by
  classical
  rw [Ring.lie_def, sub_eq_zero]
  apply LinearMap.ext
  intro p
  change pderiv i (pderiv j p) = pderiv j (pderiv i p)
  induction p using MvPolynomial.induction_on with
  | C a => simp only [pderiv_C, map_zero]
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, hp]
    split_ifs <;> simp [add_comm, add_left_comm]

/-- The canonical commutation relations on the polynomial representation. -/
theorem commutation [DecidableEq σ] (i j : σ) :
    ⁅annihilate i, create j⁆ = if i = j then (1 : E) else 0 := by
  rw [Ring.lie_def]
  apply LinearMap.ext
  intro p
  simp only [LinearMap.sub_apply, Module.End.mul_apply, annihilate_apply, create_apply, pderiv_mul,
    pderiv_X, Pi.single_apply, add_sub_cancel_right]
  by_cases h : i = j
  · subst j
    simp only [if_true, one_mul, Module.End.one_apply]
  simp only [if_neg h, if_neg (Ne.symm h), zero_mul, LinearMap.zero_apply]

end ClassicalFPP.Oscillator
