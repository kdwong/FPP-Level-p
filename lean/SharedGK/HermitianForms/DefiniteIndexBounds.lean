import SharedGK.HermitianForms.Inertia

/-! Dimension bounds for the positive and negative indices of a possibly singular form. -/

noncomputable section
namespace ClassicalFPP
open Module

set_option autoImplicit false

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (S : Submodule ℂ W) [FiniteDimensional ℂ S]

/-- In finite dimension the supremum defining a signed index is attained,
including when the corresponding definite subspace is zero. -/
theorem definiteIndex_attained (s : ℝ) :
    sSup (definiteDimensions b S s) ∈ definiteDimensions b S s := by
  apply Nat.sSup_mem _ (definiteDimensions_bounded b S s)
  refine ⟨0, 0, fun x y _ ↦ Subsingleton.elim x y, ?_⟩
  intro x hx
  exact (hx (Subsingleton.elim x 0)).elim

/-- Any linear family on which the signed diagonal is strictly positive
away from zero bounds the corresponding index from below. -/
theorem finrank_le_definiteIndex {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (s : ℝ) (f : V →ₗ[ℂ] S)
    (hf : ∀ x, x ≠ 0 → 0 < s * (b (f x : W) (f x : W)).re) :
    finrank ℂ V ≤ sSup (definiteDimensions b S s) := by
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    have h := hf x hn
    simp [hx] at h
  let e := (finBasis ℂ V).equivFun.symm
  apply le_csSup (definiteDimensions_bounded b S s)
  refine ⟨f.comp e.toLinearMap, hi.comp e.injective, fun x hx ↦ ?_⟩
  exact hf (e x) (fun h ↦ hx (e.injective (h.trans e.map_zero.symm)))

/-- The two indices have sum at most the dimension. Nondegeneracy is
unnecessary since positive and negative definite subspaces meet trivially. -/
theorem inertia_add_le_finrank :
    (inertia b S).1 + (inertia b S).2 ≤ finrank ℂ S := by
  obtain ⟨f, hf, hp⟩ := definiteIndex_attained b S 1
  obtain ⟨g, hg, hn⟩ := definiteIndex_attained b S (-1)
  have hi : Function.Injective (f.coprod g) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x, y⟩ h
    change f x + g y = 0 at h
    have hx : x = 0 := by
      by_contra hx
      have hy : y ≠ 0 := by
        intro he
        rw [he, map_zero, add_zero] at h
        exact hx (hf (h.trans f.map_zero.symm))
      have a := hp x hx
      have c := hn y hy
      rw [eq_neg_of_add_eq_zero_left h] at a
      simp only [Submodule.coe_neg, map_neg, LinearMap.neg_apply, neg_neg, one_mul] at a
      simp only [neg_one_mul, neg_pos] at c
      exact (not_lt_of_ge a.le) c
    rw [hx, map_zero, zero_add] at h
    exact Prod.ext hx (hg (h.trans g.map_zero.symm))
  simpa [inertia, Module.finrank_prod] using (f.coprod g).finrank_le_finrank_of_injective hi

end ClassicalFPP
