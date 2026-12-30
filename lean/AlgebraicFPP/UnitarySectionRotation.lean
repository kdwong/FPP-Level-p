import AlgebraicFPP.UnitarySection
import AlgebraicFPP.PairedPolynomial
import AlgebraicFPP.InvariantPermutations

/-! The infinitesimal symmetries of the matched directions. -/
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

theorem axis_weight (j : J) (a : J × Bool) :
    ⁅T.mat (j,false) (j,false),T.root a⁆ = pairedWeight j a • T.root a := by
  rw [Ring.lie_def,root,T.mat_mul,T.mat_mul]
  rcases a with ⟨i,b⟩
  by_cases h : i = j
  · subst i
    cases b <;> simp [other,pairedWeight]
  cases b <;> simp [other,pairedWeight,h,Ne.symm h]

def pairDiag (i j : J) : M :=
  T.mat (i,false) (j,false) + T.mat (i,true) (j,true)

def pairCross (i j : J) : M :=
  T.mat (i,false) (j,true) + T.mat (i,true) (j,false)

theorem pairDiag_mem (i j : J) : T.pairDiag i j ∈ compact s :=
  (compact s).add_mem (T.mat_compact _ _ rfl) (T.mat_compact _ _ rfl)

theorem pairCross_self (i : J) : T.pairCross i i = T.direction i := rfl

theorem pair_bracket (i j a b : J) :
    ⁅T.pairDiag i j,T.pairCross a b⁆ =
      (if j = a then T.pairCross i b else 0) - (if b = i then T.pairCross a j else 0) := by
  rw [Ring.lie_def]
  by_cases h : j = a <;> by_cases k : b = i <;>
    simp [pairDiag,pairCross,add_mul,mul_add,mat_mul,h,k] <;> exact add_comm _ _

/-- A simultaneous rotation in the two rows. -/
def rotation (i j : J) : M := (1/2 : ℂ) • (T.pairDiag i j - T.pairDiag j i)

theorem rotation_mem (i j : J) : T.rotation i j ∈ compact s :=
  (compact s).smul_mem _ ((compact s).sub_mem (T.pairDiag_mem i j) (T.pairDiag_mem j i))

theorem rotation_cross (i j : J) (h : i ≠ j) :
    ⁅T.rotation i j,T.pairCross i j + T.pairCross j i⁆ = T.direction i - T.direction j := by
  simp only [rotation,smul_lie,sub_lie,lie_add,pair_bracket,if_neg h,if_neg h.symm,
    if_true,pairCross_self]
  module

theorem rotation_left (i j : J) (h : i ≠ j) :
    ⁅T.rotation i j,T.direction i⁆ = -(1/2 : ℂ) • (T.pairCross i j + T.pairCross j i) := by
  rw [← T.pairCross_self]
  simp only [rotation,smul_lie,sub_lie,pair_bracket,if_neg h,if_neg h.symm,if_true]
  module

theorem rotation_right (i j : J) (h : i ≠ j) :
    ⁅T.rotation i j,T.direction j⁆ = (1/2 : ℂ) • (T.pairCross i j + T.pairCross j i) := by
  rw [← T.pairCross_self]
  simp only [rotation,smul_lie,sub_lie,pair_bracket,if_neg h,if_neg h.symm,if_true]
  module

theorem rotation_other (i j a : J) (hi : a ≠ i) (hj : a ≠ j) :
    ⁅T.rotation i j,T.direction a⁆ = 0 := by
  rw [← T.pairCross_self]
  simp [rotation,smul_lie,sub_lie,pair_bracket,hi,hi.symm,hj,hj.symm]

end Frame
end UnitarySection

end ClassicalFPP
