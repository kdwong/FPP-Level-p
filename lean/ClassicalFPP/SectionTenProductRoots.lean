import ClassicalFPP.ProductCompactRoots
import ClassicalFPP.InfinitesimalCharacter

/-! The Cartan subalgebra, roots and positive system of a product. -/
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

def cartan : LieSubalgebra ℂ N :=
  (productSubalgebra C.h D.h).comap E.toLieHom

instance : (cartan E C D).IsCartanSubalgebra := by
  let _ := productSubalgebra_isCartan C.h D.h
  exact cartan_comap_isCartan E (productSubalgebra C.h D.h)

def split : cartan E C D ≃ₗ⁅ℂ⁆ (C.h × D.h) :=
  (cartanComapEquiv E (productSubalgebra C.h D.h)).trans (productSubalgebraEquiv C.h D.h)

omit [FiniteDimensional ℂ N] [IsKilling ℂ N] in
theorem split_val (x : cartan E C D) :
    E x.val = ((split E C D x).1.val,(split E C D x).2.val) := rfl

def join : (Module.Dual ℂ C.h × Module.Dual ℂ D.h) ≃ₗ[ℂ] Module.Dual ℂ (cartan E C D) :=
  (Module.dualProdDualEquivDual ℂ C.h D.h).trans (split E C D).toLinearEquiv.dualMap

omit [FiniteDimensional ℂ N] [IsKilling ℂ N] in
theorem join_apply (α : Module.Dual ℂ C.h) (β : Module.Dual ℂ D.h) (z : cartan E C D) :
    join E C D (α,β) z = α (split E C D z).1 + β (split E C D z).2 := rfl

theorem weight_space (α : Module.Dual ℂ C.h) (β : Module.Dual ℂ D.h) :
    rootSpace (cartan E C D) (join E C D (α,β)) ≠ ⊥ ↔
      (rootSpace C.h α ≠ ⊥ ∧ β = 0) ∨ (rootSpace D.h β ≠ ⊥ ∧ α = 0) :=
  rootspace_nonzero_iff _ C.h D.h E (split E C D) (split_val E C D) α β

def left (α : C.h.root) : (cartan E C D).root :=
  rootOfLinear _ (join E C D (α.val.toLinear,0))
    ((weight_space E C D _ _).mpr (.inl ⟨α.val.genWeightSpace_ne_bot,rfl⟩)) (by
      intro he
      exact root_linear_ne_zero C.h α
        (congrArg Prod.fst ((join E C D).injective (he.trans (join E C D).map_zero.symm))))

def right (β : D.h.root) : (cartan E C D).root :=
  rootOfLinear _ (join E C D (0,β.val.toLinear))
    ((weight_space E C D _ _).mpr (.inr ⟨β.val.genWeightSpace_ne_bot,rfl⟩)) (by
      intro he
      exact root_linear_ne_zero D.h β
        (congrArg Prod.snd ((join E C D).injective (he.trans (join E C D).map_zero.symm))))

theorem left_linear (α : C.h.root) :
    (left E C D α).val.toLinear = join E C D (α.val.toLinear,0) := by ext; rfl

theorem right_linear (β : D.h.root) :
    (right E C D β).val.toLinear = join E C D (0,β.val.toLinear) := by ext; rfl

/-- Exactly one of the two components of a root is nonzero. -/
theorem alternatives (γ : (cartan E C D).root) :
    (∃ α, left E C D α = γ) ∨ ∃ β, right E C D β = γ := by
  obtain ⟨⟨α,β⟩,he⟩ := (join E C D).surjective γ.val.toLinear
  have hz : (α,β) ≠ 0 := by
    intro h
    exact root_linear_ne_zero _ γ (he.symm.trans (by rw [h,map_zero]))
  have hroot : rootSpace (cartan E C D) (join E C D (α,β)) ≠ ⊥ := by
    rw [he]
    exact γ.val.genWeightSpace_ne_bot
  rcases (weight_space E C D α β).mp hroot with ⟨ha,rfl⟩|⟨hb,rfl⟩
  · left
    refine ⟨rootOfLinear C.h α ha (fun h ↦ hz (by rw [h];rfl)), root_ext_linear _ ?_⟩
    rw [left_linear]
    exact he
  right
  refine ⟨rootOfLinear D.h β hb (fun h ↦ hz (by rw [h];rfl)), root_ext_linear _ ?_⟩
  rw [right_linear]
  exact he

def roots : (C.h.root ⊕ D.h.root) ≃ (cartan E C D).root := by
  apply Equiv.ofBijective (Sum.elim (left E C D) (right E C D))
  constructor
  · intro x y h
    have he := congrArg (fun γ : (cartan E C D).root ↦ γ.val.toLinear) h
    cases x with
    | inl α =>
      cases y with
      | inl β =>
        simp only [Sum.elim_inl,left_linear] at he
        exact congrArg Sum.inl (root_ext_linear _ (congrArg Prod.fst ((join E C D).injective he)))
      | inr β =>
        simp only [Sum.elim_inl,Sum.elim_inr,left_linear,right_linear] at he
        exact (root_linear_ne_zero C.h α (congrArg Prod.fst ((join E C D).injective he))).elim
    | inr α =>
      cases y with
      | inl β =>
        simp only [Sum.elim_inl,Sum.elim_inr,left_linear,right_linear] at he
        exact (root_linear_ne_zero D.h α (congrArg Prod.snd ((join E C D).injective he))).elim
      | inr β =>
        simp only [Sum.elim_inr,right_linear] at he
        exact congrArg Sum.inr (root_ext_linear _ (congrArg Prod.snd ((join E C D).injective he)))
  intro γ
  rcases alternatives E C D γ with ⟨α,h⟩|⟨β,h⟩
  · exact ⟨.inl α,h⟩
  exact ⟨.inr β,h⟩

def direction : cartan E C D := (split E C D).symm (C.positiveElement,D.positiveElement)

theorem left_direction (α : C.h.root) :
    (left E C D α).val (direction E C D) = α.val C.positiveElement := by
  change join E C D (α.val.toLinear,0) (direction E C D) = _
  rw [join_apply,direction,LieEquiv.apply_symm_apply,LinearMap.zero_apply,add_zero]
  rfl

theorem right_direction (β : D.h.root) :
    (right E C D β).val (direction E C D) = β.val D.positiveElement := by
  change join E C D (0,β.val.toLinear) (direction E C D) = _
  rw [join_apply,direction,LieEquiv.apply_symm_apply,LinearMap.zero_apply,zero_add]
  rfl

def positive : PositiveCartan N where
  h := cartan E C D
  positiveElement := direction E C D
  regular γ := by
    rcases alternatives E C D γ with ⟨α,rfl⟩|⟨β,rfl⟩
    · rw [left_direction]; exact C.regular α
    rw [right_direction]; exact D.regular β

end ClassicalFPP.SectionTen.ProductSystem
