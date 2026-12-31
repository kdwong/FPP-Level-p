import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFourColumns

/-! The support and the signs of the rotations on a paired-plane Cartan. -/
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


private theorem opp (p q : Fin r × Bool) : R.v q ≠ R.u p := (R.disjoint _ _).symm

theorem block_square (i : Fin r) :
    R.block i * R.block i = single (R.u (i,true)) (R.u (i,true)) (1:ℂ) +
      single (R.v (i,true)) (R.v (i,true)) (1:ℂ) + (single (R.u (i,false)) (R.u (i,false)) (1:ℂ) +
      single (R.v (i,false)) (R.v (i,false)) (1:ℂ)) := by
  simp [block,Fintype.sum_bool,Matrix.add_mul,Matrix.mul_add,R.square,
    R.distinct _ _ (show (i,true) ≠ (i,false) by simp),
    R.distinct _ _ (show (i,false) ≠ (i,true) by simp)]

theorem circle_square (i : Fin r) : R.circle i * R.circle i = -(R.block i * R.block i) := by
  rw [R.block_square]
  simp [circle,skewUnit,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    matrix_unit_prod,R.disjoint,R.opp] <;> abel

theorem circle_support (i : Fin r) :
    R.block i * R.block i * R.circle i = R.circle i := by
  rw [R.block_square]
  simp [circle,skewUnit,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    matrix_unit_prod,R.disjoint,R.opp] <;> abel

theorem circle_disjoint (h : i ≠ k) : R.block i * R.circle k = 0 ∧
    R.circle k * R.block i = 0 := by
  constructor
  · rw [←R.circle_support k,←Matrix.mul_assoc,←Matrix.mul_assoc,
      R.block_disjoint _ _ h.symm,Matrix.zero_mul,Matrix.zero_mul]
  have e : R.circle k * (R.block k * R.block k) = R.circle k := by
    rw [←neg_neg (R.block k * _),←R.circle_square,Matrix.mul_neg,←Matrix.mul_assoc,
      R.circle_square,Matrix.neg_mul,neg_neg,R.circle_support]
  rw [←e,Matrix.mul_assoc,Matrix.mul_assoc,R.block_disjoint _ _ h,Matrix.mul_zero,
    Matrix.mul_zero]

theorem circle_commute (i : Fin r) : R.block i * R.circle i = R.circle i * R.block i := by
  simp [block,Fintype.sum_bool,circle,axis,symmetricUnit,skewUnit,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,matrix_unit_prod,R.disjoint,R.opp] <;> abel

#print axioms circle_disjoint
#print axioms circle_commute
end PairedLines
end ClassicalFPP.OrdinaryGrading
