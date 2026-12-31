import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRotationLeast

/-! The least rotation degrees in a prescribed stable space. The compact
translate used to evaluate a vector may reverse any of the remaining planes. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneRotation


variable {ι V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {T : ι → End ℂ V} {P : Submodule ℂ V} {ξ : ι → ℂ}
    {R : ι → End ℂ W} {𝒮 : Set (End ℂ W)}


variable {𝒜 : Set (End ℂ V)}

structure Evaluates (T : ι → End ℂ V) (𝒜 : Set (End ℂ V))
    (R : ι → End ℂ W) (𝒮 : Set (End ℂ W)) (q : V →ₗ[ℂ] W) : Prop where
  signs : ∃ a : ι → ℤˣ, ∀ i v, q (T i v) = ((a i).val:ℂ) • R i (q v)
  lift : ∀ B ∈ 𝒮, ∃ A ∈ 𝒜, ∃ z : ℂ, ∀ v, B (q v) = q (A v) + z • q v

structure Factors (T : ι → End ℂ V) (𝒜 : Set (End ℂ V)) (R : ι → End ℂ W)
    (𝒮 : Set (End ℂ W)) (ξ : ι → ℂ) : Prop where
  finite : LocallyFinite T
  comm : ∀ i j, Function.Commute (T i) (T j)
  simple : Total R 𝒮
  least : ∃ f ∈ joint R ξ, f ≠ 0
  separate : ∀ v : V, v ≠ 0 → ∃ q, Evaluates T 𝒜 R 𝒮 q ∧ q v ≠ 0

theorem Factors.occurs (h : Factors T 𝒜 R 𝒮 ξ)
    (hp : Stable T P) (hs : ∀ A ∈ 𝒜, ∀ v ∈ P, A v ∈ P)
    {v : V} (hv : v ∈ P) (hn : v ≠ 0) :
    ∃ (a : ι → ℤˣ) (w : V), w ∈ P ∧ w ≠ 0 ∧
      ∀ i, T i w = (((a i).val:ℂ) * ξ i) • w := by
  obtain ⟨q,⟨⟨b,hb⟩,he⟩,hnq⟩ := h.separate v hn
  obtain ⟨f,hf,hnf⟩ := h.least
  let T' : ι → End ℂ V := fun i ↦ ((b i).val:ℂ) • T i
  have h' : LocallyFinite T' := by
    intro x
    obtain ⟨L,hL,hi,hx⟩ := h.finite x
    exact ⟨L,hL,fun i w hw ↦ L.smul_mem _ (hi i w hw),hx⟩
  have hc : ∀ i j, Function.Commute (T' i) (T' j) := by
    intro i j x
    simp only [T',LinearMap.smul_apply,map_smul,h.comm i j x]
    rw [smul_comm]
  have hP : Stable T' P := fun i w hw ↦ P.smul_mem _ (hp i w hw)
  have ht (i) : ((b i).val:ℂ)*((b i).val:ℂ) = 1 := by
    rw [← Int.cast_mul,←Units.val_mul,Int.units_mul_self];simp
  have hq (i) (w) : q (T' i w) = R i (q w) := by
    simp only [T',LinearMap.smul_apply,map_smul,hb,smul_smul,ht,one_smul]
  have hstable (Z) (hz : Z ∈ 𝒮) : ∀ w ∈ P.map q, Z w ∈ P.map q := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨A,ha,z,e⟩ := he Z hz
    exact ⟨A x + z • x,P.add_mem (hs A ha _ hx) (P.smul_mem _ hx),
      by rw [map_add,map_smul,e]⟩
  have hne : P.map q ≠ ⊥ := by
    intro hz
    have e : q v ∈ P.map q := ⟨v,hv,rfl⟩
    rw [hz,Submodule.mem_bot] at e
    exact hnq e
  obtain ⟨a,w,hw,hw',e⟩ := least_vector h' hc hP h.simple f hf hnf q hq hstable hne
  refine ⟨fun i ↦ b i*a i,w,hw,hw',fun i ↦ ?_⟩
  have he' := congrArg (fun v : V ↦ ((b i).val:ℂ) • v) (e i)
  simp only [T',LinearMap.smul_apply,smul_smul,ht,one_smul] at he'
  rw [he',Units.val_mul,Int.cast_mul,mul_assoc]

#print axioms Factors.occurs
end ClassicalFPP.SectionSeven.PlaneRotation
