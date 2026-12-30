import SharedGK.Modules.Basic
import AlgebraicFPP.ReflectionCosets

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

namespace ReflectionCosets
variable {i : K →* J} (C : ReflectionCosets i)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)

open Representation
theorem induced_locally_finite (h : IsLocallyFinite ρ) :
    IsLocallyFinite (C.induced ρ) := by
  intro v
  obtain ⟨S,hs,hS⟩ := h v.1
  obtain ⟨T,ht,hT⟩ := h v.2
  let U : Submodule ℂ V := S.toSubmodule ⊔ T.toSubmodule
  have hU (k : K) (x : V) (hx : x ∈ U) : ρ k x ∈ U := by
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,S.apply_mem_toSubmodule k hu,_,
      T.apply_mem_toSubmodule k hw,rfl⟩
  have hm (a : J) (w : V × V) (hw : w ∈ U.prod U) : C.value ρ a w ∈ U := by
    rcases C.either a with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [C.value_pos]
      exact hU k _ hw.1
    · rw [C.value_neg]
      exact hU k _ hw.2
  let W : Subrepresentation (C.induced ρ) := ⟨U.prod U,
    fun a w hw ↦ ⟨hm a w hw,hm (C.r*a) w hw⟩⟩
  refine ⟨W,⟨Submodule.mem_sup_left hs,Submodule.mem_sup_right ht⟩,?_⟩
  haveI : Module.Finite ℂ S.toSubmodule := hS
  haveI : Module.Finite ℂ T.toSubmodule := hT
  haveI : Module.Finite ℂ U := by unfold U; infer_instance
  let F : (U.prod U) →ₗ[ℂ] U × U :=
    { toFun := fun w ↦ (⟨w.val.1,w.property.1⟩,⟨w.val.2,w.property.2⟩)
      map_add' := fun a b ↦ rfl
      map_smul' := fun a b ↦ rfl }
  exact Module.Finite.of_injective F (fun x y e ↦ Subtype.ext
    (Prod.ext (congrArg (fun z : U × U ↦ z.1.val) e) (congrArg (fun z : U × U ↦ z.2.val) e)))

end ReflectionCosets
end ABPTV
end ClassicalFPP
