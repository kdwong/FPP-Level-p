import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOtherDegrees

/-! Rotation degrees on linear maps from a finite-dimensional spin module. -/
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


variable (X : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

def post (A : End ℂ V) : End ℂ (X →ₗ[ℂ] V) where
  toFun p := A.comp p
  map_add' p q := LinearMap.comp_add _ _ _
  map_smul' z p := by ext; simp

theorem post_apply (A : End ℂ V) (p : X →ₗ[ℂ] V) (s : X) : post X A p s = A (p s) := rfl

theorem post_finite (h : LocallyFinite T) : LocallyFinite (fun i ↦ post X (T i)) := by
  intro p
  let b := Module.finBasis ℂ X
  choose U hu hstable hmem using fun k ↦ h (p (b k))
  let L : Submodule ℂ (X →ₗ[ℂ] V) :=
    { carrier := {q | ∀ k, q (b k) ∈ U k}
      zero_mem' := fun k ↦ (U k).zero_mem
      add_mem' := fun hx hy k ↦ (U k).add_mem (hx k) (hy k)
      smul_mem' := fun z _ hx k ↦ (U k).smul_mem z (hx k) }
  let e : L →ₗ[ℂ] ∀ k, ↥(U k) :=
    { toFun q k := ⟨q.val (b k),q.property k⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hi : Function.Injective e := by
    intro q q' he
    apply Subtype.ext
    apply b.ext
    exact fun k ↦ congrArg Subtype.val (congrFun he k)
  letI := hu
  exact ⟨L,Module.Finite.of_injective e hi,fun i q hq k ↦ hstable k i _ (hq k),hmem⟩

theorem Factors.postcompose (h : Factors T 𝒜 R 𝒮 ξ) :
    Factors (fun i ↦ post X (T i)) (post X '' 𝒜) R 𝒮 ξ := by
  refine ⟨post_finite X h.finite,?_,h.simple,h.least,?_⟩
  · intro i j p
    exact LinearMap.ext fun s ↦ h.comm i j (p s)
  intro p hp
  obtain ⟨s,hs⟩ : ∃ s, p s ≠ 0 := by by_contra! e; exact hp (LinearMap.ext e)
  obtain ⟨q,⟨⟨a,ha⟩,hl⟩,hn⟩ := h.separate _ hs
  refine ⟨q.comp (LinearMap.applyₗ (R := ℂ) s),⟨⟨a,fun i z ↦ ha i (z s)⟩,?_⟩,hn⟩
  intro B hb
  obtain ⟨A,hA,z,hz⟩ := hl B hb
  exact ⟨post X A,⟨A,hA,rfl⟩,z,fun v ↦ hz (v s)⟩

#print axioms Factors.postcompose
end ClassicalFPP.SectionSeven.PlaneRotation
