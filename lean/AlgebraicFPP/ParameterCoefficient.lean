import SharedGK.Modules.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! The coefficient of a prescribed degree in polynomial dependence on a real parameter. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open Polynomial

/-- The function on the real parameter line is polynomial of degree at most
$n$, with coefficient $c$ in degree $n$. -/
def HasParameterCoefficient (n : ℕ) (f : ℝ → ℂ) (c : ℂ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ n ∧ p.coeff n = c ∧ ∀ t : ℝ, p.eval (t:ℂ) = f t

namespace HasParameterCoefficient
variable {m n : ℕ} {f g : ℝ → ℂ} {c d : ℂ}

theorem add (hf : HasParameterCoefficient n f c) (hg : HasParameterCoefficient n g d) :
    HasParameterCoefficient n (fun t ↦ f t + g t) (c+d) := by
  obtain ⟨p,hp,hc,h⟩ := hf
  obtain ⟨q,hq,hd,h'⟩ := hg
  exact ⟨p+q,(natDegree_add_le p q).trans (max_le hp hq),by rw [coeff_add,hc,hd],
    fun t ↦ by rw [eval_add,h,h']⟩

theorem smul (hf : HasParameterCoefficient n f c) (a : ℂ) :
    HasParameterCoefficient n (fun t ↦ a • f t) (a • c) := by
  obtain ⟨p,hp,hc,h⟩ := hf
  exact ⟨a • p,(natDegree_smul_le a p).trans hp,by rw [coeff_smul,hc],
    fun t ↦ by rw [eval_smul,h]⟩

theorem succ (hf : HasParameterCoefficient n f c) : HasParameterCoefficient (n+1) f 0 := by
  obtain ⟨p,hp,_,h⟩ := hf
  exact ⟨p,by omega,coeff_eq_zero_of_natDegree_lt (by omega),h⟩

theorem of_zero (h : ∀ t, f t = 0) : HasParameterCoefficient n f 0 :=
  ⟨0,by simp,by simp,fun t ↦ by rw [eval_zero,h]⟩

theorem eq_zero (hf : HasParameterCoefficient n f c) (h : ∀ t, f t = 0) : c = 0 := by
  obtain ⟨p,_,hc,hp⟩ := hf
  have hzero : p = 0 := by
    refine p.eq_zero_of_infinite_isRoot ((Set.infinite_range_of_injective
      Complex.ofReal_injective).mono ?_)
    rintro _ ⟨x,rfl⟩
    exact (hp x).trans (h x)
  rw [← hc,hzero,coeff_zero]

theorem affine_power (a b : ℂ) (n : ℕ) :
    HasParameterCoefficient n (fun t ↦ (a + (t:ℂ) * b) ^ n) (b ^ n) := by
  let p : ℂ[X] := C a + X * C b
  have hp : p.natDegree ≤ 1 := by
    refine (natDegree_add_le (C a) (X * C b)).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (by simp)
  have h₁ : p.coeff 1 = b := by simp [p]
  refine ⟨p^n,natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n hp),?_,?_⟩
  · simpa only [Nat.mul_one,h₁] using coeff_pow_of_natDegree_le (m := n) hp
  intro t
  simp [p]
  rw [mul_comm b]

end HasParameterCoefficient

end ClassicalFPP.ABPTV
