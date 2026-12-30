import AlgebraicFPP.UnitarySection
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The square and the traces of the unitary section. -/
noncomputable section
open Matrix LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySection
open ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s : I → Bool}
local notation "M" => Matrix I I ℂ
namespace Frame
variable (T : Frame s J)

/-- Diagonal matrices which have the same two entries on each pair
and vanish on the unmatched axes. -/
def pairedDiagonal (x : J → ℂ) : M :=
  ∑ a : J × Bool, x a.1 • T.mat a a

def values (x : J → ℂ) (i : I) : ℂ :=
  ∑ a : J × Bool, if T.axis a = i then x a.1 else 0

theorem values_axis (x : J → ℂ) (a : J × Bool) :
    T.values x (T.axis a) = x a.1 := by
  simp [values,T.axis.injective.eq_iff]

theorem values_zero (x : J → ℂ) (i : I) (h : i ∉ Set.range T.axis) :
    T.values x i = 0 :=
  Finset.sum_eq_zero fun a _ ↦ if_neg (fun e ↦ h ⟨a,e⟩)

theorem pairedDiagonal_eq (x : J → ℂ) :
    T.pairedDiagonal x = Matrix.diagonal (T.values x) := by
  ext i j
  rw [pairedDiagonal,Matrix.sum_apply,Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    simp [values,mat,Matrix.single_apply]
  rw [if_neg h]
  apply Finset.sum_eq_zero
  intro a _
  by_cases e : T.axis a = i
  · have hj : T.axis a ≠ j := fun b ↦ h (e.symm.trans b)
    simp [mat,Matrix.single_apply,hj]
  simp [mat,Matrix.single_apply,e]

theorem pairedDiagonal_mul (x y : J → ℂ) :
    T.pairedDiagonal x * T.pairedDiagonal y = T.pairedDiagonal (x*y) := by
  unfold pairedDiagonal
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum,Finset.sum_eq_single a]
  · rw [smul_mul_assoc,mul_smul_comm,T.mat_mul,if_pos rfl,smul_smul,Pi.mul_apply]
  · intro b _ h
    rw [smul_mul_assoc,mul_smul_comm,T.mat_mul,if_neg h.symm,smul_zero,smul_zero]
  simp

theorem section_square (x : J → ℂ) :
    T.sectionMap x ^ 2 = T.pairedDiagonal (fun i ↦ x i ^ 2) := by
  rw [sq,T.sectionMap_sum,Finset.sum_mul,pairedDiagonal]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum,Finset.sum_eq_single (other a)]
  · rw [smul_mul_assoc,mul_smul_comm,root,root,T.mat_mul,if_pos rfl,other_other,
      smul_smul,sq]
    rfl
  · intro b _ h
    rw [smul_mul_assoc,mul_smul_comm,root,root,T.mat_mul,if_neg h.symm,smul_zero,smul_zero]
  simp

theorem pairedDiagonal_pow (x : J → ℂ) (n : ℕ) :
    T.pairedDiagonal x ^ (n+1) = T.pairedDiagonal (x ^ (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ _ (n+1),ih,T.pairedDiagonal_mul,← pow_succ]

theorem pairedDiagonal_trace (x : J → ℂ) :
    (T.pairedDiagonal x).trace = 2 * ∑ i, x i := by
  rw [pairedDiagonal,Matrix.trace_sum]
  simp only [Matrix.trace_smul,mat,Matrix.trace_single_eq_same,
    smul_eq_mul,mul_one,Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib,two_mul]

end Frame
end UnitarySection

end ClassicalFPP
