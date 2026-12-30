import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Finsupp

/-! Finite compact multiplicities tested on finite-dimensional invariant spaces. -/

noncomputable section
open Module

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.CompactMultiplicity

variable {K I V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The space of maps intertwining two families of endomorphisms with a
common index set. The families need not be group actions. -/
def maps (A : I → End K V) (B : I → End K W) : Submodule K (V →ₗ[K] W) where
  carrier := {f | ∀ i v, f (A i v) = B i (f v)}
  zero_mem' := by intro i v; simp
  add_mem' := by
    intro f g hf hg i v
    simp only [LinearMap.add_apply, hf i, hg i, map_add]
  smul_mem' := by
    intro c f hf i v
    simp only [LinearMap.smul_apply, hf i, map_smul]

/-- Every finite-dimensional source has finite-dimensional space of
intertwiners to this family of endomorphisms. -/
def Admissible (B : I → End K W) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A : I → End K V), FiniteDimensional K (maps A B)

variable (B : I → End K W)

/-- The operators induced on a common invariant subspace. -/
def restriction (S : Submodule K W) (hS : ∀ i w, w ∈ S → B i w ∈ S) :
    I → End K S := fun i ↦ (B i).restrict (hS i)

/-- It suffices to test multiplicities on the finite-dimensional invariant
subspaces of the target. Restriction to the kernel of a nonzero intertwiner
reduces the dimension of the source. Its kernel on the space of intertwiners
embeds in the space of maps from the image of that intertwiner. -/
theorem admissible_of_invariant
    (h : ∀ (S : Submodule K W) [FiniteDimensional K S]
      (hS : ∀ i w, w ∈ S → B i w ∈ S),
      FiniteDimensional K (maps (restriction B S hS) B)) :
    Admissible B := by
  classical
  intro V _ _ _ A
  induction hdV : finrank K V using Nat.strong_induction_on generalizing V with
  | h d ih =>
    by_cases hzero : ∀ f : maps A B, f = 0
    · let : Subsingleton (maps A B) := ⟨fun f g ↦ (hzero f).trans (hzero g).symm⟩
      infer_instance
    push Not at hzero
    obtain ⟨f, hf⟩ := hzero
    let F : V →ₗ[K] W := f.val
    have hF : F ≠ 0 := fun e ↦ hf (Subtype.ext e)
    have hker (i : I) (v : V) (hv : v ∈ F.ker) : A i v ∈ F.ker := by
      change F (A i v) = 0
      exact (f.property i v).trans ((congrArg (B i) (LinearMap.mem_ker.mp hv)).trans (map_zero _))
    have hrng (i : I) (w : W) (hw : w ∈ F.range) : B i w ∈ F.range := by
      obtain ⟨v, rfl⟩ := hw
      exact ⟨A i v, f.property i v⟩
    let A' := restriction A F.ker hker
    let B' := restriction B F.range hrng
    let r : maps A B →ₗ[K] maps A' B :=
      { toFun := fun g ↦ ⟨g.val.comp F.ker.subtype, fun i v ↦ g.property i v.val⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hd : finrank K F.ker < d := by
      rw [← hdV]
      simpa using (Submodule.finrank_lt_finrank_of_lt
        (lt_top_iff_ne_top.mpr (mt LinearMap.ker_eq_top.mp hF) : F.ker < ⊤))
    let : FiniteDimensional K (maps A' B) := ih _ hd F.ker A' rfl
    let : FiniteDimensional K (maps B' B) := h F.range hrng
    obtain ⟨s, hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩))
    have hsection (w : F.range) : F (s w) = w.val :=
      congrArg Subtype.val (LinearMap.congr_fun hs w)
    have descend (g : r.ker) (x y : V) (he : F x = F y) : g.val.val x = g.val.val y := by
      have hz : x - y ∈ F.ker := LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self])
      have hh : g.val.val (x - y) = 0 :=
        LinearMap.congr_fun (congrArg Subtype.val (LinearMap.mem_ker.mp g.property)) ⟨x - y, hz⟩
      rwa [map_sub, sub_eq_zero] at hh
    let j : r.ker →ₗ[K] maps B' B :=
      { toFun := fun g ↦ ⟨g.val.val.comp s, fun i w ↦ by
          refine (descend g (s (B' i w)) (A i (s w)) ?_).trans (g.val.property i (s w))
          exact (hsection _).trans
            ((congrArg (B i) (hsection w).symm).trans (f.property i (s w)).symm)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hj : Function.Injective j := by
      intro g g' he
      apply Subtype.ext
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      let w := F.rangeRestrict x
      exact (descend g _ _ (hsection w)).symm.trans
        ((LinearMap.congr_fun (congrArg Subtype.val he) w).trans (descend g' _ _ (hsection w)))
    let : FiniteDimensional K r.ker := FiniteDimensional.of_injective j hj
    have hexact : Function.Exact r.ker.subtype r.rangeRestrict := by
      rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
    have hsur : Function.Surjective r.rangeRestrict :=
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
    exact Module.Finite.of_exact (R := K) (M := ↥r.ker) (N := ↥(maps A B))
      (P := ↥r.range) (f := r.ker.subtype) (g := r.rangeRestrict) hexact hsur

end ClassicalFPP.CompactMultiplicity
