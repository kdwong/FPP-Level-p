import ClassicalFPP.SectionTenProductGrading

/-! Restricting the product equivalence to embedded Lie subalgebras. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionTen.ProductSystem

variable {L M N : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M] [IsKilling ℂ M]
  [LieRing N] [LieAlgebra ℂ N] [FiniteDimensional ℂ N] [IsKilling ℂ N]
  (E : N ≃ₗ⁅ℂ⁆ (L × M)) (C : PositiveCartan L) (D : PositiveCartan M)


omit [FiniteDimensional ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ M]
  [IsKilling ℂ M] [FiniteDimensional ℂ N] [IsKilling ℂ N]

/-- A subalgebra defined by a condition on the first projection only. -/
def fullSecond (V : LieSubalgebra ℂ N) (U : LieSubalgebra ℂ L)
    (h : ∀ x, x ∈ V ↔ (E x).1 ∈ U) : V ≃ₗ⁅ℂ⁆ (U × M) where
  toFun x := (⟨_,(h x.val).mp x.property⟩,(E x.val).2)
  invFun y := ⟨E.symm (y.1.val,y.2),(h _).mpr (by rw [LieEquiv.apply_symm_apply]; exact y.1.property)⟩
  left_inv x := Subtype.ext (E.symm_apply_apply _)
  right_inv y := by
    have he := E.apply_symm_apply (y.1.val,y.2)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (Prod.snd : L × M → M) he)
  map_add' x y := by
    have he := map_add E x.val y.val
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (Prod.snd : L × M → M) he)
  map_smul' t x := by
    have he := E.map_smul t x.val
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (Prod.snd : L × M → M) he)
  map_lie' {x y} := by
    have he := E.map_lie x.val y.val
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (Prod.snd : L × M → M) he)

/-- A subalgebra supported entirely in the first summand. -/
def zeroSecond (V : LieSubalgebra ℂ N) (U : LieSubalgebra ℂ L)
    (h : ∀ x, x ∈ V ↔ (E x).1 ∈ U ∧ (E x).2 = 0) : V ≃ₗ⁅ℂ⁆ U where
  toFun x := ⟨_,((h x.val).mp x.property).1⟩
  invFun y := ⟨E.symm (y.val,0),(h _).mpr (by rw [LieEquiv.apply_symm_apply]; exact ⟨y.property,rfl⟩)⟩
  left_inv x := by
    apply Subtype.ext
    have hx := ((h x.val).mp x.property).2
    exact (congrArg E.symm (Prod.ext rfl hx.symm : ((E x.val).1,0) = E x.val)).trans
      (E.symm_apply_apply _)
  right_inv y := Subtype.ext (congrArg Prod.fst (E.apply_symm_apply (y.val,0)))
  map_add' x y := Subtype.ext (congrArg Prod.fst (map_add E x.val y.val))
  map_smul' t x := Subtype.ext (congrArg Prod.fst (E.map_smul t x.val))
  map_lie' {x y} := Subtype.ext (congrArg Prod.fst (E.map_lie x.val y.val))

end ClassicalFPP.SectionTen.ProductSystem
