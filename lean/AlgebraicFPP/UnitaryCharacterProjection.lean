import ClassicalFPP.UnitaryBlockInduction

/-! Restriction of scalar twists to the ordinary parabolic. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

/-- Subtracting the diagonal blocks from a matrix gives a bracket
with the block grading element. -/
theorem projection_bracket (x : Q.parabolic) :
    ∃ a b : g, x.val - (Q.projection x).val = ⁅a,b⁆ := by
  let t (i : Fin (p+q)) : ℂ := (d.coordinateBlock i).val
  let m : UnitaryMatrixLie p q := Matrix.of fun i j ↦ C.lie x.val i j / (t i - t j)
  refine ⟨C.lie.symm (diagonal t),C.lie.symm m,?_⟩
  apply (show Function.Injective C.lie from C.lie.injective)
  rw [map_sub,C.lie.map_lie,C.lie.apply_symm_apply,C.lie.apply_symm_apply,Ring.lie_def]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.sub_apply,Matrix.sub_apply,diagonal_mul,mul_diagonal,Q.projection_entries,
    mul_comm (m i j),← sub_mul]
  by_cases he : d.coordinateBlock i = d.coordinateBlock j
  · have ht : t i = t j := congrArg (fun k : Fin d.length ↦ (k.val : ℂ)) he
    rw [if_pos he,ht,sub_self,sub_self,zero_mul]
  have ht : t i - t j ≠ 0 := sub_ne_zero.mpr fun h ↦ he (Fin.ext (Nat.cast_injective h))
  rw [if_neg he,sub_zero]
  exact (mul_div_cancel₀ _ ht).symm

/-- A Lie character on the product is already determined on the
parabolic by its restriction to the Levi. -/
theorem character_projection {h : Type} [LieRing h] [LieAlgebra ℂ h]
    (t : (g × h) →ₗ⁅ℂ⁆ ℂ) (x : Q.parabolic) (y : h) :
    t (x.val,y) = t ((Q.projection x).val,y) := by
  obtain ⟨a,b,he⟩ := Q.projection_bracket x
  have hz : (x.val,y) - ((Q.projection x).val,y) = ⁅(a,(0 : h)),(b,(0 : h))⁆ :=
    Prod.ext he ((sub_self y).trans (lie_zero (0 : h)).symm)
  rw [← sub_eq_zero,← map_sub,hz,t.map_lie,Ring.lie_def,mul_comm,sub_self]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
