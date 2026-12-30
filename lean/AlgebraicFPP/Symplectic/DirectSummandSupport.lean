import SharedGK.Modules.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card

/-! A nonzero quotient of a subspace of a direct sum of copies of a module. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000

namespace ClassicalFPP.Representations

variable {A ι U V Y : Type*}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Y] [Module ℂ Y]

private theorem descend_range (a : U →ₗ[ℂ] V) (q : U →ₗ[ℂ] Y)
    (h : ∀ u, a u = 0 → q u = 0) :
    ∃ p : LinearMap.range a →ₗ[ℂ] Y, ∀ u, p (a.rangeRestrict u) = q u := by
  obtain ⟨s,hs⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
  refine ⟨q.comp s,fun u ↦ ?_⟩
  have he : a (s (a.rangeRestrict u)) = a u :=
    congrArg Subtype.val (LinearMap.congr_fun hs (a.rangeRestrict u))
  have hz := h (s (a.rangeRestrict u) - u) (by rw [map_sub,he,sub_self])
  exact sub_eq_zero.mp ((map_sub q _ _).symm.trans hz)

/-- Suppose that a family of intertwining maps into copies of the
same module separates vectors, with each vector having only finitely
many nonzero components. Every nonzero homomorphism out of the source
then gives a nonzero homomorphism from a stable subspace of one copy
into the same target. -/
theorem one_component
    (d : A → Module.End ℂ U) (b : A → Module.End ℂ V) (a : A → Module.End ℂ Y)
    (c : ι → U →ₗ[ℂ] V)
    (sep : ∀ u, (∀ i, c i u = 0) → u = 0)
    (fin : ∀ u, ∃ s : Finset ι, ∀ i ∉ s, c i u = 0)
    (hc : ∀ i x u, c i (d x u) = b x (c i u))
    (q : U →ₗ[ℂ] Y) (hq : ∀ x u, q (d x u) = a x (q u))
    (hn : ∃ u, q u ≠ 0) :
    ∃ (T : Submodule ℂ V) (ht : ∀ x v, v ∈ T → b x v ∈ T) (f : T →ₗ[ℂ] Y),
      (∃ v, f v ≠ 0) ∧ ∀ x (v : T), f ⟨b x v,ht x v v.property⟩ = a x (f v) := by
  let P (n : ℕ) := ∃ (s : Finset ι) (u : U),
    s.card = n ∧ q u ≠ 0 ∧ ∀ i ∉ s, c i u = 0
  have hp : ∃ n, P n := by
    obtain ⟨u,hu⟩ := hn
    obtain ⟨s,hs⟩ := fin u
    exact ⟨_,s,u,rfl,hu,hs⟩
  obtain ⟨s,u,hs,hqu,hu⟩ := Nat.find_spec hp
  obtain ⟨j,hj⟩ : s.Nonempty := by
    by_contra h
    have h0 := sep u (fun i ↦ hu i (fun hi ↦ h ⟨i,hi⟩))
    exact hqu ((congrArg q h0).trans (map_zero _))
  let S : Submodule ℂ U :=
    { carrier := {v | ∀ i ∉ s, c i v = 0}
      zero_mem' := fun _ _ ↦ map_zero _
      add_mem' := fun {v w} hv hw i hi ↦ by rw [map_add,hv i hi,hw i hi,zero_add]
      smul_mem' := fun l _ hv i hi ↦ by rw [map_smul,hv i hi,smul_zero] }
  have stable (x : A) (v : S) : d x v ∈ S := by
    intro i hi
    rw [hc,v.property i hi,map_zero]
  let π := (c j).comp S.subtype
  have ker (v : S) (h0 : π v = 0) : q v = 0 := by
    by_contra hv
    have hlt : (s.erase j).card < Nat.find hp := hs ▸ Finset.card_erase_lt_of_mem hj
    refine Nat.find_min hp hlt ⟨s.erase j,v,rfl,hv,fun i hi ↦ ?_⟩
    by_cases he : i = j
    · subst i
      exact h0
    exact v.property i (fun his ↦ hi (Finset.mem_erase.mpr ⟨he,his⟩))
  obtain ⟨f,hf⟩ := descend_range π (q.comp S.subtype) ker
  let T := LinearMap.range π
  have ht (x : A) (v : V) (hv : v ∈ T) : b x v ∈ T := by
    obtain ⟨w,rfl⟩ := hv
    exact ⟨⟨d x w,stable x w⟩,hc j x w⟩
  refine ⟨T,ht,f,⟨π.rangeRestrict ⟨u,hu⟩,?_⟩,?_⟩
  · rw [hf]
    exact hqu
  intro x v
  obtain ⟨w,rfl⟩ := (show Function.Surjective π.rangeRestrict from
    LinearMap.range_eq_top.mp π.range_rangeRestrict) v
  have he : (⟨b x (π.rangeRestrict w),ht x _ (π.rangeRestrict w).property⟩ : T) =
      π.rangeRestrict ⟨d x w,stable x w⟩ := Subtype.ext (hc j x w).symm
  rw [he,hf,hf]
  exact hq x w

end ClassicalFPP.Representations
