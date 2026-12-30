import ClassicalFPP.SectionTenProductRoots
import ClassicalFPP.SectionTenFactorCenter

/-! The coroots of the product and the inclusions of the factors. -/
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

theorem first_root_mem (μ : Module.Dual ℂ C.h) {x : L} (hx : x ∈ rootSpace C.h μ) :
    firstInclusion E x ∈ rootSpace (cartan E C D) (join E C D (μ,0)) := by
  apply (rootspace_split_iff _ C.h D.h E (split E C D) (split_val E C D) μ 0 _).mpr
  have he : E (firstInclusion E x) = (x,0) := E.apply_symm_apply _
  rw [he]
  exact ⟨⟨hx,fun h ↦ (h rfl).elim⟩,zero_mem _,fun _ ↦ rfl⟩

theorem second_root_mem (μ : Module.Dual ℂ D.h) {x : M} (hx : x ∈ rootSpace D.h μ) :
    secondInclusion E x ∈ rootSpace (cartan E C D) (join E C D (0,μ)) := by
  apply (rootspace_split_iff _ C.h D.h E (split E C D) (split_val E C D) 0 μ _).mpr
  have he : E (secondInclusion E x) = (0,x) := E.apply_symm_apply _
  rw [he]
  exact ⟨⟨zero_mem _,fun _ ↦ rfl⟩,hx,fun h ↦ (h rfl).elim⟩

private theorem coroot_image (f : L →ₗ⁅ℂ⁆ N) (hf : Function.Injective f)
    (H : PositiveCartan N) (α : C.h.root) (β : H.h.root)
    (j : Module.Dual ℂ C.h →ₗ[ℂ] Module.Dual ℂ H.h)
    (hj : ∀ (μ : Module.Dual ℂ C.h) x, x ∈ rootSpace C.h μ → f x ∈ rootSpace H.h (j μ))
    (he : j α.val.toLinear = β.val.toLinear) :
    f (C.rootSystem.coroot α).val = (H.rootSystem.coroot β).val := by
  obtain ⟨a,b,c,t,hb,hc⟩ :=
    IsKilling.exists_isSl2Triple_of_weight_isNonZero (C.h.isNonZero_coe_root α)
  have ht : IsSl2Triple (f a) (f b) (f c) := by
    refine ⟨fun h ↦ t.h_ne_zero (hf (h.trans (map_zero f).symm)),?_,?_,?_⟩
    · rw [← LieHom.map_lie,t.lie_e_f]
    · rw [← LieHom.map_lie,t.lie_h_e_nsmul,map_nsmul]
    rw [← LieHom.map_lie,t.lie_h_f_nsmul,map_neg,map_nsmul]
  have hb' := hj α.val.toLinear b hb
  have hc' := hj (-α.val.toLinear) c hc
  rw [he] at hb'
  rw [map_neg,he] at hc'
  have ht₁ := t.h_eq_coroot (C.h.isNonZero_coe_root α) hb hc
  have ht₂ := ht.h_eq_coroot (H.h.isNonZero_coe_root β) hb' hc'
  exact (congrArg f ht₁.symm).trans ht₂

theorem left_coroot (α : C.h.root) :
    split E C D ((positive E C D).rootSystem.coroot (left E C D α)) =
      (C.rootSystem.coroot α,0) := by
  have h := coroot_image C (firstInclusion E) (by
    intro x y h
    exact congrArg Prod.fst (E.symm.injective h)) (positive E C D) α (left E C D α)
    ((join E C D).toLinearMap.comp (LinearMap.inl ℂ _ _))
    (fun μ _ hx ↦ first_root_mem E C D μ hx) (left_linear E C D α).symm
  have he := congrArg E h.symm
  rw [show E (firstInclusion E (C.rootSystem.coroot α).val) = ((C.rootSystem.coroot α).val,0) from E.apply_symm_apply _] at he
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

theorem right_coroot (β : D.h.root) :
    split E C D ((positive E C D).rootSystem.coroot (right E C D β)) =
      (0,D.rootSystem.coroot β) := by
  have h := coroot_image D (secondInclusion E) (by
    intro x y h
    exact congrArg Prod.snd (E.symm.injective h)) (positive E C D) β (right E C D β)
    ((join E C D).toLinearMap.comp (LinearMap.inr ℂ _ _))
    (fun μ _ hx ↦ second_root_mem E C D μ hx) (right_linear E C D β).symm
  have he := congrArg E h.symm
  rw [show E (secondInclusion E (D.rootSystem.coroot β).val) = (0,(D.rootSystem.coroot β).val) from E.apply_symm_apply _] at he
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

end ClassicalFPP.SectionTen.ProductSystem
