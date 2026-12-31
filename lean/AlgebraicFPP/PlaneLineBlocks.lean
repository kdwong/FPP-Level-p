import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePairedLines
import AlgebraicFPP.PlaneCentralizer

/-! Equal-dimensional simultaneous split blocks, including single lines and planes. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven.SignedOrder
namespace PairedLines
variable {r : ℕ} {T J : Type} [Fintype T] [Fintype J] [DecidableEq J]
  (R : PairedLines (Fin r × T) J)

def block (i : Fin r) : Matrix J J ℂ := ∑ a, R.axis (i,a)

theorem mul_axis (i : Fin r) (b : T) :
    R.block i * R.axis (i,b) = R.axis (i,b) * R.axis (i,b) := by
  rw [block,Finset.sum_mul,Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  exact fun a _ h ↦ R.distinct _ _ (by simp [Ne.symm h])

theorem cube (i : Fin r) : R.block i * R.block i * R.block i = R.block i := by
  conv_lhs => rhs; rw [block]
  rw [Matrix.mul_sum,show R.block i = ∑ a, R.axis (i,a) from rfl]
  apply Finset.sum_congr rfl
  intro b _
  change R.block i * R.block i * R.axis (i,b) = _
  rw [mul_assoc,R.mul_axis,← mul_assoc,R.mul_axis,R.cubic]

theorem block_disjoint (i j : Fin r) (h : j ≠ i) : R.block i * R.block j = 0 := by
  rw [block,block,Matrix.sum_mul]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [Matrix.mul_sum]
  exact Finset.sum_eq_zero fun b _ ↦ R.distinct _ _ (by simp [h])

theorem nonzero [Nonempty T] (i : Fin r) : R.block i ≠ 0 := by
  obtain ⟨a⟩ := ‹Nonempty T›
  intro e
  have h := congrArg (fun M : Matrix J J ℂ ↦ M (R.u (i,a)) (R.v (i,a))) e
  simp [block,Matrix.sum_apply,R.entry] at h

theorem weights (d : Fin r → ℝ) :
    (SignedSpectrum.resolution R.block).Grading (∑ i, (d i:ℂ) • R.block i) (eigenvalue d) := by
  rw [show eigenvalue d = SignedSpectrum.value d by
    funext p
    rcases p with _|(i|i) <;> rfl]
  exact SignedSpectrum.grading R.block R.cube R.block_disjoint d

#print axioms weights
end PairedLines
end ClassicalFPP.OrdinaryGrading
