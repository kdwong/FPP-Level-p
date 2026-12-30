import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.LeviProductSubquotient

/-! Irreducibility of a factor of an exterior tensor product. -/

noncomputable section
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 460000

namespace ClassicalFPP.SectionThree

variable {G H K U V W : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A nonzero subspace of the first factor stable under its operators
generates a nonzero invariant tensor subspace. Slicing on the second
factor recovers the original subspace. -/
theorem tensor_factor_simple_left
    (r : G → Module.End ℂ U) (s : H → Module.End ℂ V) (t : K → Module.End ℂ W)
    (p : G × H → K) (hp : Function.Surjective p)
    (e : U ⊗[ℂ] V ≃ₗ[ℂ] W)
    (he : ∀ x y u v, t (p (x,y)) (e (u ⊗ₜ[ℂ] v)) =
      e (r x u ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] s y v))
    (hv : Nontrivial V)
    (ht : ∀ T : Submodule ℂ W, (∀ z w, w ∈ T → t z w ∈ T) → T = ⊥ ∨ T = ⊤)
    (S : Submodule ℂ U) (hS : ∀ x u, u ∈ S → r x u ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  letI := hv
  let b := Module.Free.chooseBasis ℂ V
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨i,hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra! h
    apply hv
    apply b.repr.injective
    ext j
    rw [map_zero,Finsupp.zero_apply,h j]
  let q := (TensorProduct.rid ℂ U).toLinearMap.comp ((b.coord i).lTensor U)
  let π := q.comp e.symm.toLinearMap
  have hs (u : U) (v : V) : π (e (u ⊗ₜ[ℂ] v)) = b.coord i v • u := by
    simp only [π,q,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      LinearMap.lTensor_tmul,TensorProduct.rid_tmul]
  have hid (u : U) : π (e (u ⊗ₜ[ℂ] b i)) = u := by rw [hs, b.coord_apply, b.repr_self, Finsupp.single_eq_same, one_smul]
  let A : Set W := {w | ∃ u ∈ S, ∃ v, w = e (u ⊗ₜ[ℂ] v)}
  let T := Submodule.span ℂ A
  have ha (u : U) (hu : u ∈ S) (v : V) : e (u ⊗ₜ[ℂ] v) ∈ T :=
    Submodule.subset_span (s := A) ⟨u,hu,v,rfl⟩
  have ht' (z : K) : T ≤ T.comap (t z) := by
    obtain ⟨⟨x,y⟩,rfl⟩ := hp z
    refine Submodule.span_le.mpr ?_
    rintro w ⟨u,hu,v,rfl⟩
    change t (p (x,y)) (e (u ⊗ₜ[ℂ] v)) ∈ T
    rw [he, map_add]
    exact T.add_mem (ha _ (hS x u hu) _) (ha _ hu _)
  rcases ht T (fun z _ h ↦ ht' z h) with h|h
  · left
    apply eq_bot_iff.mpr
    intro u hu
    have hz := ha u hu (b i)
    rw [h,Submodule.mem_bot] at hz
    rw [Submodule.mem_bot]
    exact ((hid u).symm.trans ((congrArg π hz).trans (map_zero π)))
  right
  have hπ : T ≤ S.comap π := by
    refine Submodule.span_le.mpr ?_
    rintro w ⟨u,hu,v,rfl⟩
    change π (e (u ⊗ₜ[ℂ] v)) ∈ S
    rw [hs]
    exact S.smul_mem _ hu
  apply eq_top_iff.mpr
  intro u _
  have hu : e (u ⊗ₜ[ℂ] b i) ∈ T := by rw [h]; trivial
  exact hid u ▸ (show π (e (u ⊗ₜ[ℂ] b i)) ∈ S from hπ hu)

end ClassicalFPP.SectionThree
