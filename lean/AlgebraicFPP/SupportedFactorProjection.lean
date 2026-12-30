import AlgebraicFPP.OrthogonalBlockDecomposition

/-! Projections through a product of two complementary matrix blocks. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule


attribute [local instance 100] LieRing.ofAssociativeRing

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  {o : J → J} {g : Type} [LieRing g] [LieAlgebra ℂ g]
  (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
  (H : g) (j : I → J) {k : LieSubalgebra ℂ g}
  {l : Type} [LieRing l] [LieAlgebra ℂ l]
  (e : l ≃ₗ⁅ℂ⁆ block φ (Set.range j) H)
  (L : (l × (block φ (Set.range j)ᶜ H)) ≃ₗ⁅ℂ⁆ k)
  (hL : ∀ x y, (L (x,y)).val = (e x).val + y.val)

include hL in
private theorem block_sum (X : k) :
    (e (L.symm X).1).val + (L.symm X).2.val = X.val :=
  (hL (L.symm X).1 (L.symm X).2).symm.trans (congrArg Subtype.val (L.apply_symm_apply X))

include hL in
theorem first_submatrix (X : k) :
    (φ (e (L.symm X).1).val).val.submatrix j j = (φ X.val).val.submatrix j j := by
  ext i r
  have hz : (φ (L.symm X).2.val).val (j i) (j r) = 0 := by
    by_contra h
    exact ((L.symm X).2.property.1 _ _ h).1 ⟨i,rfl⟩
  rw [← block_sum φ H j e L hL X,map_add]
  change _ = (φ (e (L.symm X).1).val).val (j i) (j r) + (φ (L.symm X).2.val).val (j i) (j r)
  rw [hz,add_zero]
  <;> rfl

include hL in
theorem second_zero_of_supported (X : k)
    (hX : Supported (Set.range j) (φ X.val).val) : (L.symm X).2 = 0 := by
  have he := block_sum φ H j e L hL X
  have hy : (L.symm X).2.val = X.val - (e (L.symm X).1).val :=
    (sub_eq_iff_eq_add.mpr (he.symm.trans (add_comm _ _))).symm
  apply Subtype.ext
  refine block_disjoint φ (Set.range j) H ⟨?_,(L.symm X).2.property.2⟩ (L.symm X).2.property
  rw [hy,map_sub]
  exact hX.sub (e (L.symm X).1).property.1

end ClassicalFPP.CompactFactor
