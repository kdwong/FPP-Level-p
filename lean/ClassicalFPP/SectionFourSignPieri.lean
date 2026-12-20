import ClassicalFPP.SplitSymplecticSignWitness

/-! The exterior multiplication map in Proposition 4.5 and its actual
naturality. Nonvanishing here precedes passage to the selected quotient. -/

noncomputable section
open Module
open scoped TensorProduct BigOperators

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def exteriorLeftMultiply (u : ExteriorAlgebra ℂ V) : Module.End ℂ (ExteriorAlgebra ℂ V) where
  toFun a := u * a
  map_add' a b := mul_add u a b
  map_smul' c a := Algebra.mul_smul_comm c u a

def exteriorPieriOperator (u v : ExteriorAlgebra ℂ V) :
    Module.End ℂ (ExteriorAlgebra ℂ V ⊗[ℂ] ExteriorAlgebra ℂ V) :=
  TensorProduct.map (exteriorLeftMultiply u) (exteriorLeftMultiply v) +
    TensorProduct.map (exteriorLeftMultiply v) (exteriorLeftMultiply u)

theorem exteriorPieriOperator_tmul (u v a b : ExteriorAlgebra ℂ V) :
    exteriorPieriOperator u v (a ⊗ₜ[ℂ] b) =
      (u * a) ⊗ₜ[ℂ] (v * b) + (v * a) ⊗ₜ[ℂ] (u * b) := rfl

theorem exteriorPieriOperator_symmetric (u v : ExteriorAlgebra ℂ V) :
    exteriorPieriOperator u v = exteriorPieriOperator v u := add_comm _ _

theorem exteriorPieriOperator_self_tmul (u a b : ExteriorAlgebra ℂ V) :
    exteriorPieriOperator u u (a ⊗ₜ[ℂ] b) = (2 : ℂ) • ((u * a) ⊗ₜ[ℂ] (u * b)) := by
  rw [exteriorPieriOperator_tmul, two_smul]

/-- Naturality for the actual exterior-algebra map induced by every
linear map, hence in particular for every element of the compact group. -/
theorem exteriorPieriOperator_natural (f : V →ₗ[ℂ] W) (u v : ExteriorAlgebra ℂ V)
    (x : ExteriorAlgebra ℂ V ⊗[ℂ] ExteriorAlgebra ℂ V) :
    TensorProduct.map (ExteriorAlgebra.map f).toLinearMap (ExteriorAlgebra.map f).toLinearMap
      (exteriorPieriOperator u v x) =
    exteriorPieriOperator (ExteriorAlgebra.map f u) (ExteriorAlgebra.map f v)
      (TensorProduct.map (ExteriorAlgebra.map f).toLinearMap (ExteriorAlgebra.map f).toLinearMap x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp only [exteriorPieriOperator_tmul, TensorProduct.map_tmul,
      map_add, AlgHom.toLinearMap_apply, map_mul]

/-- The sum appearing in Proposition 4.5 is a nonzero value of the
explicit exterior multiplication operators. -/
theorem signPieriOperator_moving_value_ne_zero
    {I : Type*} [LinearOrder I] (b : Basis I ℂ V) (S T E : Finset I)
    (hE : ∃ i ∈ E, i ∉ S ∧ i ∉ T) :
    (∑ i ∈ E, exteriorPieriOperator (b.ExteriorAlgebra {i}) (b.ExteriorAlgebra {i})
      ((b.ExteriorAlgebra S) ⊗ₜ[ℂ] (b.ExteriorAlgebra T))) ≠ 0 := by
  simpa only [exteriorPieriOperator_self_tmul] using
    splitSymplectic_sign_witness_ne_zero b S T E hE

end ClassicalFPP.SectionFour
