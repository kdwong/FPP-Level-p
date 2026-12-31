import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndPlacement
import AlgebraicFPP.SpinRealFrameAction

/-! Matrix brackets in a two-row orthogonal block. -/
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

namespace ClassicalFPP.SectionSeven.PlaneEnd
open Axes
attribute [local instance 100] LieRing.ofAssociativeRing


variable {J I : Type} [Fintype J] [DecidableEq J] {u v : J}
    (f : I ↪ J) (hu : ∀ i, u ≠ f i) (hv : ∀ i, v ≠ f i)

theorem sym_bracket {a b c d : J} (ha : a ≠ d) (hb : b ≠ c) :
    ⁅symmetricUnit a b,symmetricUnit c d⁆ =
      (if a = c then skewUnit b d else 0) + (if b = d then skewUnit a c else 0) := by
  simp only [Ring.lie_def,symmetricUnit,skewUnit,add_mul,mul_add,matrix_unit_prod,
    if_neg ha,if_neg ha.symm,if_neg hb,if_neg hb.symm,@eq_comm _ c a,@eq_comm _ d b]
  split_ifs <;> abel

theorem skew_neg (a b : J) : skewUnit a b = -skewUnit b a := by
  rw [skewUnit,skewUnit,neg_sub]

include hu in
theorem first_bracket {a b : I} (he : a ≠ b) :
    ⁅symmetricUnit u (f a),symmetricUnit u (f b)⁆ = -skewUnit (f b) (f a) := by
  rw [sym_bracket (hu _) (hu a).symm,if_pos rfl,if_neg (f.injective.ne he),
    add_zero,skew_neg]

include hu in
theorem row_bracket (a b c : I) :
    ⁅skewUnit (f b) (f a),symmetricUnit u (f c)⁆ =
      rotated (fun i ↦ symmetricUnit u (f i)) a b c := by
  rw [symmetricUnit_comm,skew_symmetric_commutator (hu _) (hu _),rotated,
    symmetricUnit_comm (f b),symmetricUnit_comm (f a)]
  simp

include hu hv in
theorem cross_bracket (h : u ≠ v) (a b : I) :
    ⁅symmetricUnit u (f a),symmetricUnit v (f b)⁆ = if a = b then -skewUnit v u else 0 := by
  rw [sym_bracket (hu _) (hv _).symm,if_neg h,zero_add,skew_neg u v]
  simp

include hu hv in
theorem col_bracket (h : u ≠ v) (a : I) :
    ⁅skewUnit v u,symmetricUnit u (f a)⁆ = symmetricUnit v (f a) := by
  rw [skew_symmetric_commutator (hv _).symm (hu _).symm,if_pos rfl,if_neg h,sub_zero]

#print axioms sym_bracket
end ClassicalFPP.SectionSeven.PlaneEnd
