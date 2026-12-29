import SharedGK.MultiplicitySpaces.MultiplicitySignatures
import SharedGK.HermitianForms.NormalizedForms

/-! Independence of the two indices in §2.1 from the positive form on a compact type. -/

noncomputable section
namespace ClassicalFPP.ABPTV

set_option autoImplicit false

variable {U W M : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W]
    [AddCommGroup M] [Module ℂ M]
    {E : M →ₗ[ℂ] U →ₗ[ℂ] W}
    {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
    {m m' : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ}

/-- On a nonzero compact type, replacing the positive reference form
multiplies the multiplicity form by a strictly positive real number.
The assertion also holds when the restriction of the given form vanishes. -/
theorem IsMultiplicityForm.exists_pos_smul [Nontrivial U]
    (hm : IsMultiplicityForm E b m) (hm' : IsMultiplicityForm E b m') :
    ∃ c : ℝ, 0 < c ∧ m' = (c : ℂ) • m := by
  obtain ⟨p, hp, h⟩ := hm
  obtain ⟨q, hq, h'⟩ := hm'
  obtain ⟨v, hv⟩ := exists_ne (0 : U)
  obtain ⟨d, hd, hpd⟩ := hp v hv
  obtain ⟨e, he, hqe⟩ := hq v hv
  refine ⟨d / e, div_pos hd he, ?_⟩
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro g
  have heq := (h f g v v).symm.trans (h' f g v v)
  rw [hpd, hqe] at heq
  have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  change m' f g = ((d / e : ℝ) : ℂ) * m f g
  apply mul_right_cancel₀ he'
  rw [← heq, Complex.ofReal_div, mul_right_comm ((d : ℂ) / e) (m f g),
    div_mul_cancel₀ _ he', mul_comm]

/-- The signature is independent of the positive reference form, both on
the full multiplicity space and on every prescribed subspace of copies. -/
theorem IsMultiplicityForm.inertia_eq [Nontrivial U]
    (hm : IsMultiplicityForm E b m) (hm' : IsMultiplicityForm E b m')
    (S : Submodule ℂ M) : inertia m S = inertia m' S := by
  obtain ⟨c, hc, rfl⟩ := hm.exists_pos_smul hm'
  exact (inertia_real_smul_of_pos m S hc).symm

/-- In a nonzero tensor factorization the reference form is invariant
whenever the ambient form is invariant and the evaluations intertwine.
This also permits the two operators in the invariance identity to be
related by the real structure on the complexified group. -/
theorem invariant_reference_of_nonzero
    (p : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hm : m ≠ 0)
    (hf : ∀ f g v w, b (E f v) (E g w) = m f g * p v w)
    (a a' : Module.End ℂ U) (d d' : Module.End ℂ W)
    (he : ∀ f v, E f (a v) = d (E f v)) (he' : ∀ f v, E f (a' v) = d' (E f v))
    (hb : ∀ x y, b (d x) (d' y) = b x y) (v w : U) : p (a v) (a' w) = p v w := by
  obtain ⟨f, g, hfg⟩ : ∃ f g, m f g ≠ 0 := by
    by_contra! h
    exact hm (LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ h f g)
  apply mul_left_cancel₀ hfg
  rw [← hf, ← hf, he, he', hb]

end ClassicalFPP.ABPTV
