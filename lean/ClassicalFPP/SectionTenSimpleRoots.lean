import ClassicalFPP.SectionTenProductRoots

/-! The simple roots of the product positive system. -/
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

/-- A positive root is simple precisely when it cannot be written as
a sum of two positive roots. -/
theorem simple_criterion (α : C.h.root) :
    α ∈ C.simpleRoots ↔ C.rootBase.IsPos α ∧
      ∀ β γ, C.rootBase.IsPos β → C.rootBase.IsPos γ →
        α.val.toLinear ≠ β.val.toLinear + γ.val.toLinear := by
  constructor
  · intro ha
    refine ⟨RootPairing.Base.isPos_of_mem_support ha,?_⟩
    intro β γ hb hg he
    have he' : C.rootSystem.root α = C.rootSystem.root β + C.rootSystem.root γ := he
    have eq := C.rootBase.height_add he'
    have ht := C.rootBase.height_one_of_mem_support ha
    change 0 < C.rootBase.height β at hb
    change 0 < C.rootBase.height γ at hg
    omega
  rintro ⟨ha,hn⟩
  have hm := ha.induction_on_add (p := fun i ↦ C.rootBase.IsPos i ∧
      (i ∈ C.simpleRoots ∨ ∃ β γ, C.rootBase.IsPos β ∧ C.rootBase.IsPos γ ∧
        i.val.toLinear = β.val.toLinear + γ.val.toLinear))
    (fun i hi ↦ ⟨RootPairing.Base.isPos_of_mem_support hi,.inl hi⟩)
    (fun i j k he hi hj ↦ by
      have h := RootPairing.Base.isPos_of_mem_support (b := C.rootBase) hj
      exact ⟨hi.1.add h he,.inr ⟨i,j,hi.1,h,he⟩⟩)
  exact hm.2.resolve_right fun ⟨β,γ,hb,hg,he⟩ ↦ hn β γ hb hg he

local notation "G" => positive E C D

theorem left_pos (α : C.h.root) :
    (G).rootBase.IsPos (left E C D α) ↔ C.rootBase.IsPos α := by
  rw [PositiveCartan.rootBase_isPos_iff,PositiveCartan.rootBase_isPos_iff]
  change 0 < ((left E C D α).val (direction E C D)).re ↔ _
  rw [left_direction]

theorem right_pos (β : D.h.root) :
    (G).rootBase.IsPos (right E C D β) ↔ D.rootBase.IsPos β := by
  rw [PositiveCartan.rootBase_isPos_iff,PositiveCartan.rootBase_isPos_iff]
  change 0 < ((right E C D β).val (direction E C D)).re ↔ _
  rw [right_direction]

private theorem product_simple_criterion (α : (cartan E C D).root) :
    α ∈ (G).simpleRoots ↔ (G).rootBase.IsPos α ∧
      ∀ β γ : (cartan E C D).root, (G).rootBase.IsPos β → (G).rootBase.IsPos γ →
        α.val.toLinear ≠ β.val.toLinear + γ.val.toLinear :=
  simple_criterion (G) α

theorem left_simple (α : C.h.root) :
    left E C D α ∈ (G).simpleRoots ↔ α ∈ C.simpleRoots := by
  rw [product_simple_criterion,simple_criterion,left_pos]
  apply and_congr_right
  intro _
  constructor
  · intro hn β γ hb hg he
    apply hn (left E C D β) (left E C D γ) ((left_pos _ _ _ _).mpr hb) ((left_pos _ _ _ _).mpr hg)
    rw [left_linear,left_linear,left_linear,← map_add,he]
    simp
  intro hn β γ hb hg he
  change (left E C D α).val.toLinear = β.val.toLinear + γ.val.toLinear at he
  rcases alternatives E C D β with ⟨b,rfl⟩|⟨b,rfl⟩ <;>
    rcases alternatives E C D γ with ⟨c,rfl⟩|⟨c,rfl⟩ <;>
      simp only [left_linear,right_linear,← map_add,(join E C D).injective.eq_iff,
        Prod.mk_add_mk,Prod.mk.injEq,add_zero,zero_add, and_true, eq_self] at he
  · exact hn b c ((left_pos _ _ _ _).mp hb) ((left_pos _ _ _ _).mp hg) he
  · exact root_linear_ne_zero D.h c he.2.symm
  · exact root_linear_ne_zero D.h b he.2.symm
  exact root_linear_ne_zero C.h α he.1

theorem right_simple (α : D.h.root) :
    right E C D α ∈ (G).simpleRoots ↔ α ∈ D.simpleRoots := by
  rw [product_simple_criterion,simple_criterion,right_pos]
  apply and_congr_right
  intro _
  constructor
  · intro hn β γ hb hg he
    apply hn (right E C D β) (right E C D γ) ((right_pos _ _ _ _).mpr hb) ((right_pos _ _ _ _).mpr hg)
    rw [right_linear,right_linear,right_linear,← map_add,he]
    simp
  intro hn β γ hb hg he
  change (right E C D α).val.toLinear = β.val.toLinear + γ.val.toLinear at he
  rcases alternatives E C D β with ⟨b,rfl⟩|⟨b,rfl⟩ <;>
    rcases alternatives E C D γ with ⟨c,rfl⟩|⟨c,rfl⟩ <;>
      simp only [left_linear,right_linear,← map_add,(join E C D).injective.eq_iff,
        Prod.mk_add_mk,Prod.mk.injEq,add_zero,zero_add, true_and, eq_self] at he
  · exact root_linear_ne_zero D.h α he.2
  · exact root_linear_ne_zero C.h b he.1.symm
  · exact root_linear_ne_zero C.h c he.1.symm
  exact hn b c ((right_pos _ _ _ _).mp hb) ((right_pos _ _ _ _).mp hg) he

end ClassicalFPP.SectionTen.ProductSystem
