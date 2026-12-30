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

variable {W : Type} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ J W)
  (d : l →ₗ⁅ℂ⁆ Module.End ℂ W)

/-- If the restriction of a representation across the determinant-one
subgroup is isomorphic to a simple module, it is itself simple. -/
theorem simple_of_projection [Nontrivial V] (hs : IsSimpleModule (jointActionAlgebra ρ σ) V)
    (f : Representation.IntertwiningMap (τ.comp C.i) ρ) (hf : Function.Bijective f)
    (he : ∀ x w, f (d x w) = σ (C.p x) (f w)) :
    IsSimpleModule (jointActionAlgebra τ d) W := by
  letI : Nontrivial W := hf.2.nontrivial
  apply (isSimpleModule_jointActionModule_iff τ d).mpr
  intro U hK hL
  have hu : U.map f.toLinearMap = ⊥ ∨ U.map f.toLinearMap = ⊤ := by
    apply (isSimpleModule_jointActionModule_iff ρ σ).mp hs
    · rintro k _ ⟨w,hw,rfl⟩
      exact ⟨τ (C.i k) w,hK (C.i k) w hw,LinearMap.congr_fun (f.isIntertwining' k) w⟩
    · rintro x _ ⟨w,hw,rfl⟩
      obtain ⟨y,rfl⟩ := C.surjective x
      exact ⟨d y w,hL y w hw, he y w⟩
  rcases hu with hu|hu
  · left
    apply eq_bot_iff.mpr
    intro w hw
    have h : f w ∈ U.map f.toLinearMap := ⟨w,hw,rfl⟩
    rw [hu] at h
    exact show w = 0 from hf.1 (h.trans (map_zero f).symm)
  · right
    apply top_unique
    intro w _
    have h : f w ∈ U.map f.toLinearMap := by rw [hu]; exact Submodule.mem_top
    obtain ⟨v,hv,e⟩ := h
    exact hf.1 e ▸ hv

end ReflectionPair
end ABPTV
end ClassicalFPP
