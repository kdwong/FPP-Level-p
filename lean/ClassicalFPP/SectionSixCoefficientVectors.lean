import ClassicalFPP.SectionSixHarmonicAdjoint

/-! Coefficient duality for the harmonic inclusion. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

open scoped ComplexConjugate
variable {U V ι : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- A nonzero coordinate of a simultaneous eigenvector has the
corresponding eigenvalue for each diagonal transformation. -/
theorem diagonal_coordinate (b : Basis ι ℂ V) (L : Module.End ℂ V)
    (d : ι → ℂ) (h : ∀ i, L (b i) = d i • b i) (i : ι) (v : V) :
    b.coord i (L v) = d i * b.coord i v := by
  have he : (b.coord i).comp L = d i • b.coord i := by
    apply b.ext
    intro j
    by_cases he : j = i
    · subst j
      simp [h]
    simp [h, Basis.coord_apply, he]
  exact LinearMap.congr_fun he v

theorem diagonal_eigenvalue (b : Basis ι ℂ V) (L : Module.End ℂ V)
    (d : ι → ℂ) (h : ∀ i, L (b i) = d i • b i) {i : ι} {v : V} {c : ℂ}
    (hi : b.coord i v ≠ 0) (hv : L v = c • v) : c = d i := by
  apply mul_right_cancel₀ hi
  rw [← diagonal_coordinate b L d h, hv, map_smul, smul_eq_mul]

theorem exists_nonzero_coordinate (b : Basis ι ℂ V) {v : V} (h : v ≠ 0) :
    ∃ i, b.coord i v ≠ 0 := by
  by_contra! hn
  apply h
  apply b.repr.injective
  ext i
  rw [map_zero]
  exact hn i

variable (H : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hs : H.IsSymm)
  (hp : ∀ v, v ≠ 0 → 0 < (H v v).re)

include hp in
theorem positive_form_ext {u v : U} (h : ∀ x, H u x = H v x) : u = v := by
  by_contra he
  have hh := hp (u - v) (sub_ne_zero.mpr he)
  rw [map_sub H, LinearMap.sub_apply, h, sub_self, Complex.zero_re] at hh
  exact lt_irrefl _ hh

include hs hp in
/-- The vectors representing the coefficients of any inclusion span
the source, even when the inclusion has a proper image. -/
theorem coefficient_vectors [FiniteDimensional ℂ U] (b : Basis ι ℂ V)
    (j : U →ₗ[ℂ] V) (hj : Function.Injective j) :
    ∃ y : ι → U, Submodule.span ℂ (Set.range y) = ⊤ ∧
      ∀ i v, H (y i) v = b.coord i (j v) := by
  choose y hy using fun i ↦ represents_coefficient H hs hp ((b.coord i).comp j)
  refine ⟨y, ?_, fun i v ↦ (hy i v).symm⟩
  by_contra h
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  obtain ⟨w, hw⟩ := represents_coefficient H hs hp f
  have hw₀ : w = 0 := by
    apply hj
    rw [map_zero]
    by_contra hn
    obtain ⟨i, hi⟩ := exists_nonzero_coordinate b hn
    apply hi
    have hz : f (y i) = 0 := hk (Submodule.subset_span (Set.mem_range_self _))
    exact (hy i w).trans ((hs.eq w (y i)).symm.trans (by rw [← hw, hz, map_zero]))
  apply hf
  ext v
  rw [hw, hw₀, map_zero]

include hp in
/-- Passing a diagonal, self-adjoint action through coefficient
duality conjugates the diagonal scalars. -/
theorem coefficient_action (b : Basis ι ℂ V) (j : U →ₗ[ℂ] V) (y : ι → U)
    (hy : ∀ i v, H (y i) v = b.coord i (j v))
    (L : Module.End ℂ U) (M : Module.End ℂ V) (d : ι → ℂ)
    (hL : ∀ u v, H (L u) v = H u (L v)) (hM : ∀ i, M (b i) = d i • b i)
    (he : ∀ u, j (L u) = M (j u)) (i : ι) : L (y i) = conj (d i) • y i := by
  apply positive_form_ext H hp
  intro v
  rw [hL, hy, he, diagonal_coordinate b M d hM, map_smulₛₗ, LinearMap.smul_apply, hy,
    smul_eq_mul, starRingEnd_self_apply]

end ClassicalFPP.SectionSix
