import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRotationOrbit

/-! A common character in a quotient occurs in the space itself for a locally finite
commuting family. No semisimplicity of the family is necessary. -/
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

variable {ι V : Type} [AddCommGroup V] [Module ℂ V]
    {T : ι → End ℂ V} {P : Submodule ℂ V} {ξ : ι → ℂ}

def Stable (T : ι → End ℂ V) (P : Submodule ℂ V) : Prop :=
  ∀ i, ∀ v ∈ P, T i v ∈ P

def Differs (T : ι → End ℂ V) (ξ : ι → ℂ) (L S : Submodule ℂ V) : Prop :=
  ∀ i, ∀ v ∈ L, T i v - ξ i • v ∈ S

theorem smaller {L S : Submodule ℂ V} (hs : S < L)
    (hl : Stable T L) (hd : Differs T ξ L S)
    (A : End ℂ V) (ha : ∀ i v, T i (A v) = A (T i v))
    (hs' : ∀ v ∈ L, A v ∈ S) (hn : ∃ v ∈ L, A v ≠ 0) :
    ∃ L' S' : Submodule ℂ V, L' < L ∧ S' < L' ∧ Stable T L' ∧ Differs T ξ L' S' := by
  obtain ⟨v,hv,hv'⟩ := hn
  let K := L ⊓ LinearMap.ker A
  by_cases h : K ≤ S
  · refine ⟨L.map A,S.map A,lt_of_le_of_lt (Submodule.map_le_iff_le_comap.mpr
      (fun x hx ↦ hs' x hx)) hs,lt_of_le_not_ge (Submodule.map_mono hs.le) ?_,?_,?_⟩
    · intro he
      apply hs.not_ge
      intro w hw
      obtain ⟨u,hu,he'⟩ := he (show A w ∈ L.map A from ⟨w,hw,rfl⟩)
      have hm : w-u ∈ S := h ⟨L.sub_mem hw (hs.le hu),LinearMap.mem_ker.mpr (by
        rw [map_sub,he',sub_self])⟩
      simpa using S.add_mem hm hu
    · rintro i _ ⟨w,hw,rfl⟩
      exact ⟨_,hl i w hw,(ha _ _).symm⟩
    rintro i _ ⟨w,hw,rfl⟩
    exact ⟨_,hd i w hw,by rw [map_sub,map_smul,ha]⟩
  refine ⟨K,K ⊓ S,lt_of_le_not_ge inf_le_left (fun hh ↦ hv' (hh hv).2),
    lt_of_le_not_ge inf_le_left (fun hh ↦ h (hh.trans inf_le_right)),?_,?_⟩
  · exact fun i x hx ↦ ⟨hl i x hx.1,LinearMap.mem_ker.mpr
      (by rw [←ha,LinearMap.mem_ker.mp hx.2,map_zero])⟩
  exact fun i x hx ↦ ⟨⟨L.sub_mem (hl i x hx.1) (L.smul_mem _ hx.1),
    LinearMap.mem_ker.mpr (by rw [map_sub,←ha,map_smul,LinearMap.mem_ker.mp hx.2,
      map_zero,smul_zero,sub_zero])⟩,hd i x hx.1⟩

theorem right_weight (ht : LocallyFinite T) (hc : ∀ i j, Function.Commute (T i) (T j))
    (hP : Stable T P) (f : Dual ℂ V) (hf : ∀ i, ∀ v ∈ P, f (T i v) = ξ i * f v)
    {x : V} (hx : x ∈ P) (hn : f x ≠ 0) :
    ∃ y ∈ P, y ≠ 0 ∧ ∀ i, T i y = ξ i • y := by
  let Q (n : ℕ) := ∃ L S : Submodule ℂ V, Module.Finite ℂ L ∧ finrank ℂ L = n ∧
    L ≤ P ∧ S < L ∧ Stable T L ∧ Differs T ξ L S
  obtain ⟨U,hu,hi,hm⟩ := ht x
  let L := U ⊓ P
  let _ := hu
  let _ : Module.Finite ℂ L := Module.Finite.of_injective
    (Submodule.inclusion (show L ≤ U from inf_le_left)) (Submodule.inclusion_injective _)
  have hL : Stable T L := fun i v hv ↦ ⟨hi i v hv.1,hP i v hv.2⟩
  have ex : ∃ n, Q n := by
    refine ⟨_,L,L ⊓ LinearMap.ker f,inferInstance,rfl,inf_le_right,
      lt_of_le_not_ge inf_le_left (fun h ↦ hn (h (show x ∈ L from ⟨hm,hx⟩)).2),hL,?_⟩
    intro i v hv
    exact ⟨L.sub_mem (hL i v hv) (L.smul_mem _ hv),
      LinearMap.mem_ker.mpr (by rw [map_sub,hf _ _ hv.2,map_smul,smul_eq_mul,sub_self])⟩
  obtain ⟨E,S,hE,hk,hP',hs,hst,hd⟩ := Nat.find_spec ex
  obtain ⟨y,hy,hy'⟩ := SetLike.exists_of_lt hs
  refine ⟨y,hP' hy,fun e ↦ hy' (e ▸ S.zero_mem),fun i ↦ ?_⟩
  by_contra h
  let A : End ℂ V := T i - ξ i • LinearMap.id
  have ha (j) (v) : T j (A v) = A (T j v) := by
    change T j (T i v - ξ i • v) = T i (T j v) - ξ i • T j v
    rw [map_sub,map_smul,hc j i v]
  obtain ⟨B,C,hb,ht,h₁,h₂⟩ := smaller hs hst hd A ha (hd i) ⟨y,hy,sub_ne_zero.mpr h⟩
  let _ := hE
  let _ : Module.Finite ℂ B := Module.Finite.of_injective (Submodule.inclusion hb.le)
    (Submodule.inclusion_injective _)
  have hlt : finrank ℂ B < Nat.find ex := hk ▸ Submodule.finrank_lt_finrank_of_lt hb
  exact Nat.find_min ex hlt ⟨B,C,inferInstance,rfl,hb.le.trans hP',ht,h₁,h₂⟩

#print axioms right_weight
end ClassicalFPP.SectionSeven.PlaneRotation
