import SharedGK.Modules.Basic
import ClassicalFPP.FirstLevel

/-! Extension of the invariant Hermitian form across a compact scalar circle. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle

variable {K J V : Type} [Group K] [Group J] [AddCommGroup V] [Module ℂ V]

variable {W : Type} [AddCommGroup W] [Module ℂ W]
  (e : V ≃ₗ[ℂ] W) (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)

def transport : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ :=
  (H.comp e.symm.toLinearMap).compl₂ e.symm.toLinearMap

theorem transport_apply (v w : V) : transport e H (e v) (e w) = H v w := by
  change H (e.symm (e v)) (e.symm (e w)) = H v w
  rw [e.symm_apply_apply,e.symm_apply_apply]

theorem nondegenerate (h : H.Nondegenerate) : (transport e H).Nondegenerate := by
  constructor
  · intro v hv
    apply e.symm.injective
    rw [map_zero]
    refine h.1 _ fun w ↦ ?_
    have ht : H (e.symm v) (e.symm (e w)) = 0 := hv (e w)
    rwa [e.symm_apply_apply] at ht
  · intro v hv
    apply e.symm.injective
    rw [map_zero]
    refine h.2 _ fun w ↦ ?_
    have ht : H (e.symm (e w)) (e.symm v) = 0 := hv (e w)
    rwa [e.symm_apply_apply] at ht

theorem compact_scalar (r : Module.End ℂ V) (s : Module.End ℂ W)
    (hr : ∀ v w, H (r v) (r w) = H v w)
    (c : ℂ) (hc : star c * c = 1) (he : ∀ v, s (e v) = c • e (r v)) :
    ∀ v w, transport e H (s v) (s w) = transport e H v w := by
  intro v w
  obtain ⟨x,rfl⟩ := e.surjective v
  obtain ⟨y,rfl⟩ := e.surjective w
  rw [he,he,map_smulₛₗ (transport e H),LinearMap.smul_apply,map_smul,transport_apply,hr,transport_apply]
  change star c * (c * H x y) = _
  rw [← mul_assoc,hc,one_mul]

theorem lie_scalar (r : Module.End ℂ V) (s : Module.End ℂ W)
    (hr : ∀ v w, H (r v) w + H v (r w) = 0)
    (c : ℂ) (hc : star c = -c) (he : ∀ v, s (e v) = e (r v) + c • e v) :
    ∀ v w, transport e H (s v) w + transport e H v (s w) = 0 := by
  intro v w
  obtain ⟨x,rfl⟩ := e.surjective v
  obtain ⟨y,rfl⟩ := e.surjective w
  rw [he,he,map_add,LinearMap.add_apply,map_smulₛₗ,LinearMap.smul_apply,map_add,map_smul]
  simp only [transport_apply,starRingEnd_apply,hc,neg_smul]
  linear_combination hr x y

/-- Transport preserves both strict signs on the whole subspace. -/
theorem indefinite_iff (S : Submodule ℂ V) :
    IndefiniteOn (transport e H) (S.map e.toLinearMap) ↔ IndefiniteOn H S := by
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,_,⟨w,hw,rfl⟩,hp,hn⟩
    exact ⟨v,hv,w,hw,by simpa only [LinearEquiv.coe_coe,transport_apply] using hp,
      by simpa only [LinearEquiv.coe_coe,transport_apply] using hn⟩
  · rintro ⟨v,hv,w,hw,hp,hn⟩
    exact ⟨e v,⟨v,hv,rfl⟩,e w,⟨w,hw,rfl⟩,by rwa [transport_apply],by rwa [transport_apply]⟩

end ABPTV.ScalarCircle
end ClassicalFPP
