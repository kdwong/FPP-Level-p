import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFibre
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Joint eigenfunctionals for a locally finite set of endomorphisms. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix


namespace PlaneRotation

variable {ι R V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (T : ι → End ℂ V) (p : R → V →ₗ[ℂ] W) (a : R → ι → ℂ)

def joint (T : ι → End ℂ V) (ξ : ι → ℂ) : Submodule ℂ (Dual ℂ V) where
  carrier := {f | ∀ i v, f (T i v) = ξ i * f v}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg i v
    rw [LinearMap.add_apply,hf i v,hg i v,LinearMap.add_apply,mul_add]
  smul_mem' := by
    intro c f hf i v
    rw [LinearMap.smul_apply,hf i v,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

def LocallyFinite (T : ι → End ℂ V) : Prop :=
  ∀ v : V, ∃ L : Submodule ℂ V, Module.Finite ℂ L ∧ (∀ i, ∀ x ∈ L, T i x ∈ L) ∧ v ∈ L

theorem orbit {B : Type} [CommRing B] [HopfAlgebra ℂ B] (c : TauCeti.Comodule ℂ B V)
    (ω : ι → Dual ℂ B) : LocallyFinite (fun i ↦ rowAction c (ω i)) := by
  let _ := c
  intro v
  obtain ⟨L,hL,hv⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := B) v
  refine ⟨L.toSubmodule,hL,?_,hv⟩
  intro i x hx
  have h := rowAction_natural (ω i) L.subtype ⟨x,hx⟩
  exact (show rowAction c (ω i) x = _ from h).symm ▸
    (rowAction (inferInstance : TauCeti.Comodule ℂ B L) (ω i) ⟨x,hx⟩).property

variable (hl : LocallyFinite T) (hs : ∀ x, (∀ t, p t x = 0) → x = 0)
    (hp : ∀ t i x, p t (T i x) = a t i • p t x)
include hl hs hp in
theorem annihilates {ξ : ι → ℂ} {f : Dual ℂ V} (hf : f ∈ joint T ξ)
    (x : V) (hx : ∀ t, a t = ξ → p t x = 0) : f x = 0 := by
  by_contra hn
  let P (n : ℕ) := ∃ L : Submodule ℂ V, Module.Finite ℂ L ∧ finrank ℂ L = n ∧
    (∀ i, ∀ z ∈ L, T i z ∈ L) ∧ ∃ z ∈ L, f z ≠ 0 ∧ ∀ t, a t = ξ → p t z = 0
  obtain ⟨L,hL,ht,hxL⟩ := hl x
  have ex : ∃ n, P n := ⟨_,L,hL,rfl,ht,_,hxL,hn,hx⟩
  obtain ⟨E,hE,hk,he,z,hz,hf₀,hz₀⟩ := Nat.find_spec ex
  obtain ⟨t,ht⟩ : ∃ t, p t z ≠ 0 := by
    by_contra! h
    exact hf₀ ((congrArg f (hs z h)).trans (map_zero f))
  obtain ⟨i,hi⟩ : ∃ i, ξ i ≠ a t i := by
    by_contra! h
    exact ht (hz₀ t (funext h).symm)
  let D := E ⊓ LinearMap.ker (p t)
  have hlt : D < E := lt_of_le_of_ne inf_le_left
    (fun e ↦ ht ((show z ∈ D from e.symm ▸ hz).2))
  let _ := hE
  let _ : Module.Finite ℂ D := Module.Finite.of_injective (Submodule.inclusion hlt.le) (Submodule.inclusion_injective _)
  have hlt' : finrank ℂ D < Nat.find ex := hk ▸ Submodule.finrank_lt_finrank_of_lt hlt
  apply Nat.find_min ex hlt'
  refine ⟨D,inferInstance,rfl,?_,T i z - a t i • z,?_,?_,?_⟩
  · intro j v hv
    refine ⟨he j v hv.1,?_⟩
    apply LinearMap.mem_ker.mpr
    rw [hp,LinearMap.mem_ker.mp hv.2,smul_zero]
  · exact ⟨E.sub_mem (he i z hz) (E.smul_mem _ hz),LinearMap.mem_ker.mpr (by
      rw [map_sub,hp,map_smul,sub_self])⟩
  · rw [map_sub,hf i z,map_smul,smul_eq_mul,← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr hi) hf₀
  intro u hu
  rw [map_sub,hp,map_smul,hz₀ u hu,smul_zero,smul_zero,sub_self]

#print axioms annihilates
end PlaneRotation
end ClassicalFPP.SectionSeven
