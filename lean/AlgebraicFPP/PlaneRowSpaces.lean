import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRowProjection
import ClassicalFPP.SectionSevenEvenTorus

/-! Weights of one cyclic row and of the entire compact representation. -/

noncomputable section
open Module
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {M : Type} [AddCommGroup M] [Module ℂ M]


namespace TwoRows


variable {A B : Subalgebra ℂ (End ℂ M)} {u : M} {r : ℕ}
  (h : TwoRows A B) (P : TopProjection B u) (hu : u ≠ 0)
  (T : Fin r → End ℂ M) (hT : ∀ i, T i ∈ A)

def subspace (A : Subalgebra ℂ (End ℂ M)) (u : M)
    (T : Fin r → End ℂ M) (w : Fin r → ℤ) : Submodule ℂ (cyclic A u) where
  carrier := {v | weight T (fun i ↦ (w i : ℂ)) v.val}
  zero_mem' := fun i ↦ by simp
  add_mem' := by
    intro x y hx hy i
    change T i (x.val + y.val) = _
    rw [map_add,hx i,hy i,Submodule.coe_add,smul_add]
  smul_mem' := by
    intro c x hx i
    change T i (c • x.val) = _
    rw [map_smul,hx i,Submodule.coe_smul,smul_comm]

def occurs (T : Fin r → End ℂ M) (w : Fin r → ℤ) :=
  ∃ x : M, x ≠ 0 ∧ weight T (fun i ↦ (w i : ℂ)) x

include h P hu hT
theorem occ (w : Fin r → ℤ) : subspace A u T w ≠ ⊥ ↔ occurs T w := by
  constructor
  · intro ne
    by_contra h₀
    apply ne
    apply eq_bot_iff.mpr
    exact fun v hv ↦ (show v = 0 from Subtype.ext (by
      by_contra hn
      exact h₀ ⟨v.val,hn,hv⟩))
  intro hh he
  obtain ⟨x,hx,hW⟩ := hh
  obtain ⟨b,hb,hm,hz⟩ := h.flip.moves P hu hx
  have hs : (⟨b x,hm⟩ : cyclic A u) ∈ subspace A u T w := by
    intro i
    change T i (b x) = _
    rw [h.commute _ (hT i) _ hb,hW i,map_smul]
  rw [he] at hs
  exact hz (congrArg Subtype.val (show (⟨b x,hm⟩ : cyclic A u) = 0 from hs))

theorem span_weights {ι : Type} (e : Basis ι ℂ M)
    (he : ∀ j, ∃ w : Fin r → ℤ, weight T (fun i ↦ (w i : ℂ)) (e j)) :
    (⨆ w, subspace A u T w) = ⊤ := by
  let p : M →ₗ[ℂ] cyclic A u := P.p.val.codRestrict _ (h.flip.project P hu)
  let W := ⨆ w, subspace A u T w
  have hw : ⊤ ≤ W.comap p := by
    rw [←e.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    obtain ⟨w,hw⟩ := he j
    apply Submodule.mem_comap.mpr
    apply (le_iSup (subspace A u T) w)
    intro i
    change T i (P.p.val (e j)) = _
    rw [h.commute _ (hT i) _ P.p.property,hw i,map_smul]
    rfl
  apply top_unique
  intro v _
  have hp : p v.val = v := by
    obtain ⟨a,ha,ha'⟩ := express v
    apply Subtype.ext
    change P.p.val v.val = v.val
    rw [←ha',←h.commute _ ha _ P.p.property,P.fixes]
  exact hp ▸ (show p v.val ∈ W from hw (Submodule.mem_top (x := v.val)))

theorem even_row {ι : Type} (e : Basis ι ℂ M)
    (he : ∀ j, ∃ w : Fin r → ℤ, weight T (fun i ↦ (w i : ℂ)) (e j))
    (l : Fin r → ℕ) (hd : Diagram (highestRow l ∅) (occurs T))
    (hw : weight T (fun i ↦ (highestRow l ∅ i : ℂ)) u)
    (ht : ∀ v ∈ cyclic A u, weight T (fun i ↦ (highestRow l ∅ i : ℂ)) v → v ∈ ℂ ∙ u) :
    ∃ U : EvenRow l (⟨u,self_mem A u⟩ : cyclic A u),
      U.HasTorus (fun i ↦ act u (⟨T i,hT i⟩ : A)) := by
  have hs : subspace A u T (highestRow l ∅) = ℂ ∙ (⟨u,self_mem A u⟩ : cyclic A u) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw))
    intro v hv
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (ht v.val v.property hv)
    exact Submodule.mem_span_singleton.mpr ⟨a,Subtype.ext ha⟩
  have heq : (fun w ↦ subspace A u T w ≠ ⊥) = occurs T :=
    funext fun w ↦ propext (h.occ P hu T hT w)
  refine ⟨⟨subspace A u T,h.span_weights P hu T hT e he,heq.symm ▸ hd,hs,
    fun eq ↦ hu (congrArg Subtype.val eq)⟩,fun w v hv i ↦ ?_⟩
  exact Subtype.ext (hv i)

end TwoRows
end ClassicalFPP.SectionSeven
