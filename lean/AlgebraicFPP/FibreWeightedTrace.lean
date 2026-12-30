import AlgebraicFPP.Symplectic.FibreMatrices

/-! Restriction of a weighted diagonal sum to a single eigenspace. -/
noncomputable section
open Matrix LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace PolarRestriction.Fibre
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {w t z : I → ℝ} {x : ℝ}
  (e : J ≃ {i // w i = x})
local notation "N" => Matrix J J ℂ

theorem extend_axis (X : N) (i j : J) :
    extend e X (e i).val (e j).val = X i j :=
  congrArg (fun Y : N ↦ Y i j) (restrict_extend e X)

theorem extend_sum (X : N) (c : I → ℂ) :
    ∑ i, c i * extend e X i i = ∑ j, c (e j).val * X j j := by
  symm
  refine Fintype.sum_of_injective (fun u ↦ (e u).val)
    (fun _ _ h ↦ e.injective (Subtype.ext h)) _ _ ?_ (fun i ↦ ?_)
  · intro i hi
    have hn : w i ≠ x := fun h ↦
      hi ⟨e.symm ⟨i,h⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,h⟩)⟩
    rw [(extend_inside e X).1 i hn,mul_zero]
  rw [extend_axis]

theorem extend_trace (X : N) : Matrix.trace (extend e X) = Matrix.trace X := by
  simpa only [one_mul,Matrix.trace,Matrix.diag_apply] using extend_sum e X (fun _ ↦ 1)

end PolarRestriction.Fibre

end ClassicalFPP
