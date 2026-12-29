import SharedGK.Modules.Basic
import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.HermitianSignature

/-! Positive and negative indices on the image of the compact morphism. -/

noncomputable section

namespace ClassicalFPP
open Module
set_option autoImplicit false

universe u
variable {V W : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)

/-- Dimensions of subspaces on which the real part of the diagonal of
the form, multiplied by the sign $s$, is positive definite. -/
def definiteDimensions (S : Submodule ℂ W) (s : ℝ) : Set ℕ :=
  {n | ∃ f : (Fin n → ℂ) →ₗ[ℂ] S, Function.Injective f ∧
    ∀ x, x ≠ 0 → 0 < s * (b (f x : W) (f x : W)).re}

/-- The positive and negative indices of the restriction to a finite-dimensional
subspace. The definition allows a degenerate restriction. -/
def inertia (S : Submodule ℂ W) : ℕ × ℕ :=
  (sSup (definiteDimensions b S 1), sSup (definiteDimensions b S (-1)))

variable {b H} {S : Submodule ℂ W} {T : Submodule ℂ V}

theorem definiteDimensions_bounded (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (S : Submodule ℂ W)
    [FiniteDimensional ℂ S] (s : ℝ) : BddAbove (definiteDimensions b S s) := by
  refine ⟨finrank ℂ S, ?_⟩
  rintro n ⟨f, hf, _⟩
  simpa using f.finrank_le_finrank_of_injective hf

theorem inertia_mono [FiniteDimensional ℂ T] (f : S →ₗ[ℂ] T) (hf : Function.Injective f)
    (he : ∀ v, H (f v : V) (f v : V) = b (v : W) (v : W)) :
    inertia b S ≤ inertia H T := by
  have h (s : ℝ) : definiteDimensions b S s ⊆ definiteDimensions H T s := by
    rintro n ⟨g, hg, h⟩
    refine ⟨f.comp g, hf.comp hg, fun x hx ↦ ?_⟩
    rw [LinearMap.comp_apply, he]
    exact h x hx
  exact ⟨csSup_le_csSup' (definiteDimensions_bounded H T 1) (h 1),
    csSup_le_csSup' (definiteDimensions_bounded H T (-1)) (h (-1))⟩

/-- The image of the given injection already has the required two indices.
The middle term measures only the intersection with the bottom layer. -/
theorem BottomLayerFormEmbedding.inertia_le {c : ℝ} (e : BottomLayerFormEmbedding b H c S T)
    [FiniteDimensional ℂ T] (U : Submodule ℂ V) (hu : ∀ v, (e.map v : V) ∈ U) :
    inertia ((c : ℂ) • b) S ≤ inertia H (T ⊓ U) ∧
      inertia H (T ⊓ U) ≤ inertia H T := by
  have h : T ⊓ U ≤ T := inf_le_left
  let _ : FiniteDimensional ℂ (T ⊓ U : Submodule ℂ V) :=
    FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)
  let f := (T.subtype.comp e.map).codRestrict (T ⊓ U) (fun v ↦ ⟨(e.map v).property, hu v⟩)
  refine ⟨inertia_mono f ?_ (fun v ↦ e.form_eq v v),
    inertia_mono (Submodule.inclusion h) (Submodule.inclusion_injective h) (fun _ ↦ rfl)⟩
  intro x y hxy
  have hz := congrArg (fun z : ↥(T ⊓ U : Submodule ℂ V) ↦ (z : V)) hxy
  exact e.injective (Subtype.ext hz)

private theorem definiteIndex_eq [FiniteDimensional ℂ S] (s : ℝ)
    {P N : Submodule ℂ S} (hc : IsCompl P N)
    (hp : ∀ x ∈ P, x ≠ 0 → 0 < s * (b (x : W) (x : W)).re)
    (hn : ∀ x ∈ N, x ≠ 0 → s * (b (x : W) (x : W)).re < 0) :
    sSup (definiteDimensions b S s) = finrank ℂ P := by
  apply le_antisymm
  · apply csSup_le'
    rintro n ⟨f, hf, hpos⟩
    have hi : Function.Injective (N.mkQ.comp f) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      by_contra h
      have hne : f x ≠ 0 := fun he ↦ h (hf (he.trans f.map_zero.symm))
      exact (not_lt_of_ge (hpos x h).le) (hn (f x) hx hne)
    have hi' : n ≤ finrank ℂ (S ⧸ N) := by
      simpa using (N.mkQ.comp f).finrank_le_finrank_of_injective hi
    have h₁ := N.finrank_quotient_add_finrank
    have h₂ := Submodule.finrank_add_eq_of_isCompl hc
    omega
  · apply le_csSup (definiteDimensions_bounded b S s)
    let e := (finBasis ℂ P).equivFun.symm
    refine ⟨P.subtype.comp e.toLinearMap, Subtype.val_injective.comp e.injective, fun x hx ↦ ?_⟩
    exact hp (e x) (e x).property (fun h ↦ hx (e.injective
      ((Subtype.ext h : e x = 0).trans e.map_zero.symm)))

/-- For a nondegenerate orthogonal decomposition the two indices are precisely
the dimensions of the positive and negative summands. -/
theorem HermitianSignatureDecomposition.inertia_eq [FiniteDimensional ℂ S]
    (d : HermitianSignatureDecomposition b S) :
    inertia b S = (finrank ℂ d.positive, finrank ℂ d.negative) := by
  refine Prod.ext (definiteIndex_eq 1 d.complement ?_ ?_)
    (definiteIndex_eq (-1) d.complement.symm ?_ ?_)
  · simpa using d.positiveDefinite
  · simpa using d.negativeDefinite
  · simpa using d.negativeDefinite
  · simpa using d.positiveDefinite

end ClassicalFPP
