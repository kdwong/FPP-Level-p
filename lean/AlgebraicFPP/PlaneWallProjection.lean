import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLineBlocks
import AlgebraicFPP.PlaneGradingBlocks

/-! The signed eigenspaces of a wall and their centralizer. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.SignedOrder
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ}


namespace PairedLines
open SectionSeven.Axes

open OrdinaryInduction
variable {r : ℕ} {i k : Fin r} (R : PairedLines (Fin r × Bool) J)
    {y : Fin r → ℝ} {t : ℝ}


def part (t u : ℝ) : ℝ := if |u| = |t| then u/t else 0

theorem part_eigen (y : Fin r → ℝ) (t : ℝ) (p : Spaces r) :
    eigenvalue (part t ∘ y) p = part t (eigenvalue y p) := by
  rcases p with _ | (i|i)
  · change (0:ℝ) = part t 0
    simp [part]
  · rfl
  change -part t (y i) = part t (-(y i))
  simp only [part,abs_neg,neg_div]
  split <;> simp

def grade (y : Fin r → ℝ) := ∑ n, (y n:ℂ) • R.block n

theorem part_commute (t : ℝ) (A : Matrix J J ℂ) (hA : ⁅R.grade y,A⁆ = 0) :
    ⁅R.grade (part t ∘ y),A⁆ = 0 := by
  apply (R.weights y).commutes (R.weights (part t ∘ y)) _ _ hA
  intro p q he
  rw [part_eigen,part_eigen,he]

theorem part_mul {j : Fin r} (h : y j = t * part t (y j)) :
    R.block j * (R.grade y - (t:ℂ) • R.grade (part t ∘ y)) = 0 ∧
    (R.grade y - (t:ℂ) • R.grade (part t ∘ y)) * R.block j = 0 := by
  have he : (y j:ℂ) = (t:ℂ) * (part t (y j):ℂ) := by exact_mod_cast h
  have left (z : Fin r → ℝ) :
      R.block j * R.grade z = (z j:ℂ) • (R.block j * R.block j) := by
    rw [grade,Matrix.mul_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),Matrix.mul_smul]
    exact fun n _ hn ↦ by rw [Matrix.mul_smul,R.block_disjoint _ _ hn,smul_zero]
  have right (z : Fin r → ℝ) :
      R.grade z * R.block j = (z j:ℂ) • (R.block j * R.block j) := by
    rw [grade,Matrix.sum_mul,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),Matrix.smul_mul]
    exact fun n _ hn ↦ by rw [Matrix.smul_mul,R.block_disjoint _ _ hn.symm,smul_zero]
  constructor
  · rw [Matrix.mul_sub,Matrix.mul_smul,left,left,smul_smul,he,Function.comp_apply,sub_self]
  rw [Matrix.sub_mul,Matrix.smul_mul,right,right,smul_smul,he,Function.comp_apply,sub_self]

theorem part_cut (ht : t ≠ 0) :
    R.grade (part t ∘ y) * (R.grade y - (t:ℂ) • R.grade (part t ∘ y)) = 0 ∧
    (R.grade y - (t:ℂ) • R.grade (part t ∘ y)) * R.grade (part t ∘ y) = 0 := by
  have h (n) (hn : part t (y n) ≠ 0) : y n = t * part t (y n) := by
    unfold part at hn ⊢
    split
    · field_simp
    next hh => exact (hn (if_neg hh)).elim
  constructor
  · conv_lhs => lhs; unfold grade
    rw [Matrix.sum_mul]
    apply Finset.sum_eq_zero
    intro n _
    rw [Function.comp_apply,Matrix.smul_mul]
    by_cases hn : part t (y n) = 0
    · rw [hn,Complex.ofReal_zero,zero_smul]
    rw [(R.part_mul (h n hn)).1,smul_zero]
  conv_lhs => rhs; unfold grade
  rw [Matrix.mul_sum]
  apply Finset.sum_eq_zero
  intro n _
  rw [Function.comp_apply,Matrix.mul_smul]
  by_cases hn : part t (y n) = 0
  · rw [hn,Complex.ofReal_zero,zero_smul]
  rw [(R.part_mul (h n hn)).2,smul_zero]

#print axioms part_commute
#print axioms part_cut
end PairedLines
end ClassicalFPP.OrdinaryGrading
