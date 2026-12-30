import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourMatrixRootOperators

/-! A character of the matrix Lie algebra is fixed by its values on
the diagonal units. The assertion includes the empty matrix algebra. -/

noncomputable section
open Matrix LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 430000
namespace ClassicalFPP.SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_character_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι ℂ →ₗ⁅ℂ⁆ ℂ) (a : ℂ)
    (ha : ∀ i, f (single i i 1) = a) (X : Matrix ι ι ℂ) : f X = a * X.trace := by
  refine Matrix.induction_on' X ?_ ?_ ?_
  · rw [map_zero,trace_zero,mul_zero]
  · intro Y Z hY hZ
    rw [map_add,trace_add,mul_add,hY,hZ]
  intro i j z
  by_cases h : j = i
  · subst j
    have ht : (single i i z).trace = z := by
      simp [Matrix.trace,Matrix.single_apply]
    have hz : single i i z = z • single i i (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [ht,hz,map_smul,ha,smul_eq_mul,mul_comm]
  have hb : ⁅single i i (1 : ℂ),single i j z⁆ = single i j z := by
    rw [Ring.lie_def,single_mul_single_same,one_mul,
      single_mul_single_of_ne _ i j i h,sub_zero]
  have hv := f.map_lie (single i i 1) (single i j z)
  rw [hb,Ring.lie_def,mul_comm,sub_self] at hv
  have ht : (single i j z).trace = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i
    · subst k
      simp [Matrix.single_apply,h,Ne.symm h]
    simp [Matrix.single_apply,hk,Ne.symm hk]
  rw [hv,ht,mul_zero]

end ClassicalFPP.SectionFour
