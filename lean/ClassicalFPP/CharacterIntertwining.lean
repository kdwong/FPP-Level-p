import SharedGK.Modules.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The multiplicity of a character on its own representation space. -/
noncomputable section
open Representation
namespace ClassicalFPP
set_option autoImplicit false
set_option maxHeartbeats 520000

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

theorem finrank_character_intertwining
    {τ : Representation ℂ K V} {σ : Representation ℂ K W}
    (hd : Module.finrank ℂ V = 1) (e : V ≃ₗ[ℂ] W) (he : ∀ k v, e (τ k v) = σ k (e v)) :
    Module.finrank ℂ (τ.IntertwiningMap σ) = 1 := by
  letI : FiniteDimensional ℂ V := .of_finrank_eq_succ hd
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ V by rw [hd]; exact Nat.one_pos)
  let a : τ.IntertwiningMap σ := ⟨e.toLinearMap,fun k ↦ LinearMap.ext (he k)⟩
  have ha : a ≠ 0 := by
    intro h
    apply hv
    apply e.injective
    rw [map_zero]
    change a v = 0
    rw [h]
    rfl
  apply (finrank_eq_one_iff_of_nonzero' a ha).mpr
  intro f
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hd (e.symm (f v))
  have heq : c • e v = f v := by rw [← map_smul,hc,e.apply_symm_apply]
  refine ⟨c,IntertwiningMap.ext (LinearMap.ext fun w ↦ ?_)⟩
  obtain ⟨d,rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hd w
  change c • e (d • v) = f (d • v)
  rw [map_smul,map_smul,smul_comm,heq]

end ClassicalFPP
