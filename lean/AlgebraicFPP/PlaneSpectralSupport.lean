import SharedGK.Modules.Basic

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
open Module

variable {ι α V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (e : Basis α ℂ V) (H : ι → End ℂ V) (w : α → ι → ℂ)
  (he : ∀ u i, H i (e u) = w u i • e u)

include he in
/-- A nonzero coefficient of a simultaneous eigenvector has the specified weight. -/
theorem support_weight {v : V} {t : ι → ℂ} (hv : ∀ i, H i v = t i • v)
    {u : α} (hu : e.repr v u ≠ 0) : w u = t := by
  classical
  funext i
  have eq : (e.coord u).comp (H i) = w u i • e.coord u := by
    apply e.ext
    intro a
    rw [LinearMap.comp_apply,he a i,map_smul,LinearMap.smul_apply]
    by_cases h : a = u
    · subst a
      rfl
    simp [Basis.coord_apply,Basis.repr_self_apply,h]
  have h := LinearMap.congr_fun eq v
  rw [LinearMap.comp_apply,hv,map_smul,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul] at h
  exact mul_right_cancel₀ hu h.symm

include he in
/-- A weight of multiplicity one determines a single line. -/
theorem scalar_of_weight (hw : Function.Injective w) {v : V} (u : α)
    (hv : ∀ i, H i v = w u i • v) : v = e.repr v u • e u := by
  classical
  apply e.repr.injective
  ext a
  by_cases ha : a = u
  · subst a
    simp [Basis.repr_self_apply]
  have hz : e.repr v a = 0 := by
    by_contra hn
    exact ha (hw (support_weight e H w he hv hn))
  simp [hz,Basis.repr_self_apply,Ne.symm ha]

include he in
/-- Evaluation at one point separates each weight space when every
weight occurs at most once and no basis element vanishes at that point. -/
theorem evaluation_injective_on_weight (hw : Function.Injective w)
    (f : V →ₗ[ℂ] W) (hf : ∀ u, f (e u) ≠ 0)
    {v : V} {t : ι → ℂ} (hv : ∀ i, H i v = t i • v) (h : f v = 0) : v = 0 := by
  classical
  by_contra hn
  obtain ⟨u,hu⟩ : ∃ u, e.repr v u ≠ 0 := by
    by_contra! hc
    apply hn
    exact e.forall_coord_eq_zero_iff.mp hc
  have hwv := support_weight e H w he hv hu
  subst t
  have heq := scalar_of_weight e H w he hw u hv
  exact smul_ne_zero hu (hf u) ((map_smul f (e.repr v u) (e u)).symm.trans
    ((congrArg f heq.symm).trans h))

/-- A restriction on the support is equivalent to membership in the
span of the allowed basis vectors, also for infinite-dimensional spaces. -/
theorem mem_of_support (v : V) (S : Set V)
    (h : ∀ u, e.repr v u ≠ 0 → e u ∈ S) : v ∈ Submodule.span ℂ S := by
  rw [← e.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro u hu
  exact Submodule.smul_mem _ _ (Submodule.subset_span (h u (Finsupp.mem_support_iff.mp hu)))

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
