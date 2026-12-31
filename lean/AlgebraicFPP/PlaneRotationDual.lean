import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRotationOrbit

/-! Transposed operators on the extremal joint eigenspace. -/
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

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι R V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (T : ι → End ℂ V) (p : R → V →ₗ[ℂ] W) (a : R → ι → ℂ)
    (hl : LocallyFinite T) (hs : ∀ x, (∀ t, p t x = 0) → x = 0)
    (hp : ∀ t i x, p t (T i x) = a t i • p t x)

include hl hs hp in
theorem joint_eq (t : R) (hu : ∀ u, a u = a t → u = t) :
    joint T (a t) = (p t).dualMap.range := by
  apply le_antisymm
  · intro f hf
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    refine (Submodule.mem_dualAnnihilator _).mpr fun x hx ↦
      annihilates T p a hl hs hp hf x fun u h ↦ ?_
    rw [hu u h]
    exact hx
  rintro _ ⟨f,rfl⟩ i x
  change f (p t (T i x)) = a t i * f (p t x)
  rw [hp,map_smul,smul_eq_mul]

include hl hs hp in
theorem finite_nontrivial [FiniteDimensional ℂ W] (t : R) (hu : ∀ u, a u = a t → u = t)
    (hn : p t ≠ 0) :
    Module.Finite ℂ (joint T (a t)) ∧ Nontrivial (joint T (a t)) := by
  rw [joint_eq T p a hl hs hp t hu]
  refine ⟨inferInstance,Submodule.nontrivial_iff_ne_bot.mpr ?_⟩
  intro h
  apply hn
  apply LinearMap.ext
  intro v
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  have hm : (p t).dualMap f ∈ (p t).dualMap.range := ⟨f,rfl⟩
  rw [h,Submodule.mem_bot] at hm
  exact LinearMap.congr_fun hm v

theorem invariant {ξ : ι → ℂ} {f : Dual ℂ V} (hf : f ∈ joint T ξ)
    (D : End ℂ V) (hc : ∀ i, ⁅T i,D⁆ = 0) : f.comp D ∈ joint T ξ := by
  intro i x
  have h : T i (D x) - D (T i x) = 0 := LinearMap.congr_fun (hc i) x
  change f (D (T i x)) = ξ i * f (D x)
  rw [← sub_eq_zero.mp h,hf i]

include hl hs hp in
theorem vanishes {ξ : ι → ℂ} {f : Dual ℂ V} (hf : f ∈ joint T ξ)
    (D : End ℂ V) (i : ι) (w : ℂ) (hc : ⁅T i,D⁆ = w • D)
    (h : ∀ t, a t i ≠ ξ i - w) : f.comp D = 0 := by
  have hfi : f.comp D ∈ joint (fun _ : Unit ↦ T i) (fun _ ↦ ξ i - w) := by
    intro _ x
    have e : T i (D x) - D (T i x) = w • D x := LinearMap.congr_fun hc x
    change f (D (T i x)) = (ξ i - w) * f (D x)
    have hd : D (T i x) = T i (D x) - w • D x := by rw [← e,sub_sub_cancel]
    rw [hd,map_sub,hf i,map_smul,smul_eq_mul,sub_mul]
  have hi : LocallyFinite (fun _ : Unit ↦ T i) := by
    intro x
    obtain ⟨S,hS,hx,hy⟩ := hl x
    exact ⟨S,hS,fun _ ↦ hx i,hy⟩
  exact LinearMap.ext fun x ↦ annihilates (fun _ : Unit ↦ T i) p
    (fun t _ ↦ a t i) hi hs (fun t _ ↦ hp t i) hfi x
    (fun t ht ↦ (h t (congrFun ht ())).elim)

#print axioms finite_nontrivial
#print axioms vanishes
end PlaneRotation
end ClassicalFPP.SectionSeven
