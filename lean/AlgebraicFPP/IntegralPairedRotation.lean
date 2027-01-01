import SharedGK.Modules.Basic
import AlgebraicFPP.SpinRealFrameAction
import AlgebraicFPP.IntegralFlagNumbering

/-! The diagonal rotation centralizes a split element precisely when
the two split entries in the plane agree. -/

noncomputable section
open Matrix Module LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 480000
namespace ClassicalFPP.OrdinaryGrading.PairedAxes
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J S : Type} [DecidableEq J] [Fintype J] [Fintype S]
    (l r : S ↪ J) (hd : ∀ i j, l i ≠ r j)

def rotation (i j : S) : Matrix J J ℂ := skewUnit (l j) (l i) + skewUnit (r j) (r i)

def split (x : S → ℂ) : Matrix J J ℂ := ∑ i, x i • symmetricUnit (l i) (r i)

include hd in
theorem commutes (x : S → ℂ) {i j : S} (he : x i = x j) :
    ⁅rotation l r i j,split l r x⁆ = 0 := by
  classical
  rw [rotation,add_lie,split,lie_sum,lie_sum]
  have h₁ (t : S) :
      ⁅skewUnit (l j) (l i), x t • symmetricUnit (l t) (r t)⁆ =
      (if t = i then x t • symmetricUnit (l j) (r t) else 0) -
      (if t = j then x t • symmetricUnit (l i) (r t) else 0) := by
    rw [lie_smul,skew_symmetric_commutator (hd j t).symm (hd i t).symm,smul_sub]
    simp only [EmbeddingLike.apply_eq_iff_eq, smul_ite,smul_zero]
  have h₂ (t : S) :
      ⁅skewUnit (r j) (r i), x t • symmetricUnit (l t) (r t)⁆ =
      (if t = i then x t • symmetricUnit (l t) (r j) else 0) -
      (if t = j then x t • symmetricUnit (l t) (r i) else 0) := by
    rw [lie_smul,symmetricUnit_comm (l t) (r t),
      skew_symmetric_commutator (hd t j) (hd t i),smul_sub,
      symmetricUnit_comm (r j),symmetricUnit_comm (r i)]
    simp only [EmbeddingLike.apply_eq_iff_eq, smul_ite,smul_zero]
  simp only [h₁,h₂,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,he]
  abel

include hd in
theorem split_entries (x : S → ℂ) (i j : S) :
    split l r x (r i) (l j) + split l r x (r i) (r j) =
    if i = j then x i else 0 := by
  classical
  simp only [split,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,symmetricUnit,
    Matrix.add_apply,Matrix.single_apply, hd, fun i j ↦ (hd i j).symm,
    EmbeddingLike.apply_eq_iff_eq, false_and,and_false,if_false,zero_add,add_zero,mul_zero,
    Finset.sum_const_zero]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [eq_comm]
  intro a _ ha
  simp [ha,ha.symm]

include hd in
theorem rotation_entries (i j v w : S) :
    rotation l r i j (r v) (l w) + rotation l r i j (r v) (r w) =
    (if v = j ∧ w = i then 1 else 0) - (if v = i ∧ w = j then 1 else 0) := by
  classical
  simp [rotation,skewUnit,Matrix.single_apply,hd,fun i j ↦ (hd i j).symm,eq_comm]

#print axioms commutes
end ClassicalFPP.OrdinaryGrading.PairedAxes
