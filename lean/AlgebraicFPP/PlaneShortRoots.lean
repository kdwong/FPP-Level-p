import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndMatrices

/-! Compact and noncompact short roots involving the unpaired direction. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 460000

namespace ClassicalFPP.SectionSeven.LeadingTerm
open Axes
attribute [local instance 100] LieRing.ofAssociativeRing
variable {J I : Type} [DecidableEq J] [Fintype J]

theorem skew_commutator {i j k t : J} (hi : t ≠ i) (hj : t ≠ j) :
    ⁅skewUnit i j,skewUnit k t⁆ =
      (if k = j then skewUnit i t else 0) - (if k = i then skewUnit j t else 0) := by
  rw [Ring.lie_def]
  simp only [skewUnit,sub_mul,mul_sub,matrix_unit_prod,
    if_neg hi,if_neg hj,if_neg (Ne.symm hi),if_neg (Ne.symm hj)]
  simp only [@eq_comm _ j k, @eq_comm _ i k]
  split_ifs <;> abel

variable [DecidableEq I] (p : I × Bool ↪ J) (c : J) (hc : ∀ z, c ≠ p z)

def turn (i : I) := Complex.I • skewUnit (p (i,true)) (p (i,false))

def extended (i : I) := symmetricUnit (p (i,false)) c + Complex.I • symmetricUnit (p (i,true)) c

def short (i : I) := skewUnit (p (i,false)) c - Complex.I • skewUnit (p (i,true)) c

include hc in
theorem extended_weight (i j : I) :
    ⁅turn p i,extended p c j⁆ = if j = i then extended p c j else 0 := by
  rw [turn,extended,smul_lie,lie_add,lie_smul,skew_symmetric_commutator (hc _) (hc _),
    skew_symmetric_commutator (hc _) (hc _)]
  by_cases h : j = i
  · subst j
    simp [smul_add,smul_smul,Complex.I_mul_I,add_comm]
  simp [h]

include hc in
theorem short_weight (i j : I) :
    ⁅turn p i,short p c j⁆ = if j = i then -short p c j else 0 := by
  rw [turn,short,smul_lie,lie_sub,lie_smul,skew_commutator (hc _) (hc _),
    skew_commutator (hc _) (hc _)]
  by_cases h : j = i
  · subst j
    simp [smul_sub,smul_smul,Complex.I_mul_I,sub_eq_add_neg,smul_add,add_comm]
  simp [h]

def pair (i j : I) :=
  symmetricUnit (p (i,false)) (p (j,false)) + symmetricUnit (p (i,true)) (p (j,true))

def cross (i j : I) :=
  symmetricUnit (p (i,true)) (p (j,false)) - symmetricUnit (p (i,false)) (p (j,true))

include hc in
theorem short_action (i j : I) (hne : i ≠ j) :
    ⁅short p c j,extended p c i⁆ = pair p i j + Complex.I • cross p i j := by
  have hm (v w : Bool) : ⁅skewUnit (p (j,w)) c, symmetricUnit (p (i,v)) c⁆ =
      symmetricUnit (p (i,v)) (p (j,w)) := by
    have he : p (i,v) ≠ p (j,w) := fun h ↦ hne (congrArg Prod.fst (p.injective h))
    rw [symmetricUnit_comm,skew_symmetric_commutator he (hc _).symm,if_pos rfl,if_neg (hc _),
      sub_zero,symmetricUnit_comm]
  rw [short,extended,sub_lie,lie_add,lie_smul,hm,hm,smul_lie,lie_add,lie_smul,hm,hm,
    smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,pair,cross,smul_sub]
  abel

#print axioms short_action
end ClassicalFPP.SectionSeven.LeadingTerm
