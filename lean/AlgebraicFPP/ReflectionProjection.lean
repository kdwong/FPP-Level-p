import SharedGK.Modules.Basic
import AlgebraicFPP.ReflectionPair

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J : Type} [Group K] [Group J]

variable {g l : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]

namespace ReflectionPair
variable {H : HarishChandraPair K g} {Q : HarishChandraPair J l} (C : ReflectionPair H Q)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

variable [Nontrivial V] (hs : IsSimpleModule (jointActionAlgebra ρ σ) V)
  (W : Submodule ℂ (V × V))
  (hc : ∀ a v, v ∈ W → C.compact ρ a v ∈ W)
  (hl : ∀ x v, v ∈ W → C.differential σ x v ∈ W)

include hs hc hl in
theorem surjective_fst (hne : W ≠ ⊥) :
    Function.Surjective ((LinearMap.fst ℂ V V).comp W.subtype) := by
  let f := (LinearMap.fst ℂ V V).comp W.subtype
  have hm : LinearMap.range f = ⊥ ∨ LinearMap.range f = ⊤ := by
    apply (isSimpleModule_jointActionModule_iff ρ σ).mp hs
    · rintro k _ ⟨v,rfl⟩
      change ρ k v.val.1 ∈ LinearMap.range f
      refine ⟨⟨_,hc (C.i k) v.val v.property⟩,?_⟩
      exact C.cosets.value_pos ρ k v.val
    · rintro x _ ⟨v,rfl⟩
      obtain ⟨y,rfl⟩ := C.surjective x
      exact ⟨⟨_,hl y v.val v.property⟩,rfl⟩
  refine LinearMap.range_eq_top.mp (hm.resolve_left ?_)
  intro h
  have he (v) (hv : v ∈ W) : v.1 = 0 := by
    have e : f ⟨v,hv⟩ ∈ LinearMap.range f := LinearMap.mem_range_self f _
    rw [h] at e
    exact e
  apply hne
  apply eq_bot_iff.mpr
  intro v hv
  have hv' := hc C.cosets.r v hv
  change C.cosets.induced ρ C.cosets.r v ∈ W at hv'
  rw [C.cosets.induced_reflection] at hv'
  exact show v = 0 from Prod.ext (he v hv) (he _ hv')

include hs hc hl in
theorem injective_fst (hne : W ≠ ⊤) :
    Function.Injective ((LinearMap.fst ℂ V V).comp W.subtype) := by
  let T := W.comap (LinearMap.inl ℂ V V)
  have hm : T = ⊥ ∨ T = ⊤ := by
    apply (isSimpleModule_jointActionModule_iff ρ σ).mp hs
    · intro k v hv
      obtain ⟨b,hb⟩ := C.cosets.conjugate k
      have e := hc (C.i k) (v,0) hv
      change C.cosets.induced ρ (C.i k) (v,0) ∈ W at e
      rw [C.cosets.induced_subgroup ρ k b hb,map_zero] at e
      exact e
    · intro x v hv
      obtain ⟨y,rfl⟩ := C.surjective x
      have e := hl y (v,0) hv
      rw [C.differential_apply,map_zero] at e
      exact e
  have h : T = ⊥ := by
    refine hm.resolve_right fun h ↦ hne ?_
    have mem (v : V) : (v,0) ∈ W := show v ∈ T from h.symm ▸ Submodule.mem_top
    apply top_unique
    rintro ⟨v,w⟩ _
    have e := hc C.cosets.r (w,0) (mem w)
    change C.cosets.induced ρ C.cosets.r (w,0) ∈ W at e
    rw [C.cosets.induced_reflection] at e
    simpa using W.add_mem (mem v) e
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro v hv
  rw [LinearMap.mem_ker] at hv
  rw [Submodule.mem_bot]
  have e := hc C.cosets.r v.val v.property
  change C.cosets.induced ρ C.cosets.r v.val ∈ W at e
  change v.val.1 = 0 at hv
  rw [C.cosets.induced_reflection,hv] at e
  have hv' : v.val.2 ∈ T := e
  rw [h] at hv'
  exact Subtype.ext (Prod.ext hv hv')

end ReflectionPair
end ABPTV
end ClassicalFPP
