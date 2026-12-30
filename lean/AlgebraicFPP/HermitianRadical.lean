import SharedGK.HermitianForms.HermitianInertiaDimension
import SharedGK.HermitianForms.DefiniteIndexBounds

/-! Removing the radical of a finite-dimensional Hermitian form. -/

noncomputable section

namespace ClassicalFPP
open Module

set_option autoImplicit false

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {h : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
  {S : Submodule ℂ V} {T : Submodule ℂ W}

/-- A linear map preserving the diagonal is injective on each definite
subspace. Its kernel may be nontrivial on the ambient space. -/
theorem inertia_le_of_diagonal [FiniteDimensional ℂ T]
    (f : S →ₗ[ℂ] T) (he : ∀ x : S, h (f x : W) (f x : W) = b (x : V) (x : V)) :
    inertia b S ≤ inertia h T := by
  have hsub (s : ℝ) : definiteDimensions b S s ⊆ definiteDimensions h T s := by
    rintro n ⟨g, _, hg⟩
    have hp (x : Fin n → ℂ) (hx : x ≠ 0) :
        0 < s * (h ((f.comp g) x : W) ((f.comp g) x : W)).re := by
      rw [LinearMap.comp_apply, he]
      exact hg x hx
    refine ⟨f.comp g, (injective_iff_map_eq_zero _).mpr ?_, hp⟩
    intro x hx
    by_contra hn
    have h' := hp x hn
    simp [hx] at h'
  exact ⟨csSup_le_csSup' (definiteDimensions_bounded h T 1) (hsub 1),
    csSup_le_csSup' (definiteDimensions_bounded h T (-1)) (hsub (-1))⟩

/-- Projection along the radical preserves the entire Hermitian form.
The dimension of its nondegenerate complement equals the sum of the
positive and negative indices, including for a degenerate restriction. -/
theorem exists_hermitian_projection (hb : b.IsSymm) (S : Submodule ℂ V)
    [FiniteDimensional ℂ S] :
    ∃ (K : Submodule ℂ S) (π : S →ₗ[ℂ] K),
      (∀ x : K, π (x : S) = x) ∧
      (∀ x y : S, b (π x : S) (π y : S) = b x y) ∧
      finrank ℂ K = (inertia b S).1 + (inertia b S).2 := by
  let m := b.domRestrict₁₂ S S
  have hm : m.IsSymm := hb.domRestrict S
  let R := LinearMap.ker m
  obtain ⟨K, hc⟩ := Submodule.exists_isCompl R
  let π := K.projectionOnto R hc.symm
  have hπ (x : K) : π (x : S) = x := Submodule.projectionOnto_apply_left hc.symm x
  have hl (x : S) : m (π x : S) = m x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply LinearMap.mem_ker.mp
    change (π x : S) - x ∈ R
    apply (Submodule.projectionOnto_apply_eq_zero_iff hc.symm).mp
    change π ((π x : S) - x) = 0
    rw [map_sub, hπ, sub_self]
  have he (x y : S) : m (π x : S) (π y : S) = m x y := by
    rw [hl, ← hm.eq (π y : S) x, hl, hm.eq]
  let q := m.domRestrict₁₂ K K
  have hq : q.SeparatingRight := by
    intro y hy
    have hy' : m (y : S) = 0 := by
      apply LinearMap.ext
      intro x
      rw [← hm.eq x (y : S), ← hl x]
      have hz : m (π x : S) (y : S) = 0 := hy (π x)
      rw [hz, map_zero]
      rfl
    have hz : π (y : S) = 0 :=
      (Submodule.projectionOnto_apply_eq_zero_iff hc.symm).mpr (LinearMap.mem_ker.mpr hy')
    exact (hπ y).symm.trans hz
  refine ⟨K, π, hπ, he, ?_⟩
  let f : S →ₗ[ℂ] (⊤ : Submodule ℂ K) := π.codRestrict ⊤ (fun _ ↦ Submodule.mem_top)
  let g : (⊤ : Submodule ℂ K) →ₗ[ℂ] S := K.subtype.comp (⊤ : Submodule ℂ K).subtype
  have hi : inertia b S = inertia q ⊤ := le_antisymm
    (inertia_le_of_diagonal f (fun x ↦ he x x))
    (inertia_le_of_diagonal g (fun _ ↦ rfl))
  rw [hi]
  exact (inertia_add_eq_finrank (hm.domRestrict K) hq).symm

end ClassicalFPP
