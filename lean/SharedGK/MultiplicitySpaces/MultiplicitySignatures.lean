import SharedGK.HermitianForms.Inertia

/-! Signature on the space of copies of a compact type, as in §2.1. -/

noncomputable section

namespace ClassicalFPP.ABPTV

open Module
set_option autoImplicit false

universe u

variable {U : Type*} {V : Type*} {W : Type*} {X : Type*} {M N : Type u} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]

section
variable [AddCommMonoid M] [Module ℂ M] [AddCommMonoid N] [Module ℂ N]

/-- For a type $U$ in $W$ the map $E$ evaluates the compact intertwiners.
The multiplicity form is the second factor of the restricted form after a
positive definite form on the type is fixed. -/
def IsMultiplicityForm (E : M →ₗ[ℂ] U →ₗ[ℂ] W)
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (m : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) : Prop :=
  ∃ p : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ,
    (∀ v, v ≠ 0 → ∃ d : ℝ, 0 < d ∧ p v v = (d : ℂ)) ∧
    ∀ f g v w, b (E f v) (E g w) = m f g * p v w

/-- The multiplicity space consisting of copies contained in the indicated image. -/
def copiesIn (E : N →ₗ[ℂ] V →ₗ[ℂ] X) (I : Submodule ℂ X) : Submodule ℂ N where
  carrier := {f | ∀ x, E f x ∈ I}
  zero_mem' := by
    intro x
    simp
  add_mem' := by
    intro f g hf hg x
    rw [map_add, LinearMap.add_apply]
    exact I.add_mem (hf x) (hg x)
  smul_mem' := by
    intro c f hf x
    rw [map_smul, LinearMap.smul_apply]
    exact I.smul_mem c (hf x)

/-- A map of multiplicity spaces together with an injection of the two type
spaces. The pairing agrees on the resulting pure tensors up to a positive
scalar. Every copy in the image belongs to the prescribed bottom layer. -/
def MultiplicityTransfer (E : M →ₗ[ℂ] U →ₗ[ℂ] W) (F : N →ₗ[ℂ] V →ₗ[ℂ] X)
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (h : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ)
    (I : Submodule ℂ X) : Prop :=
  ∃ (i : U →ₗ[ℂ] V) (j : M →ₗ[ℂ] N) (c : ℝ), Function.Injective i ∧ 0 < c ∧
    (∀ f v, F (j f) v ∈ I) ∧
    ∀ f g v w, h (F (j f) (i v)) (F (j g) (i w)) = (c : ℂ) * b (E f v) (E g w)

variable {E : M →ₗ[ℂ] U →ₗ[ℂ] W} {F : N →ₗ[ℂ] V →ₗ[ℂ] X}
  {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {h : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ} {I : Submodule ℂ X}

theorem MultiplicityTransfer.smul (t : MultiplicityTransfer E F b h I) (z : ℂ) :
    MultiplicityTransfer E F (z • b) (z • h) I := by
  obtain ⟨i, j, c, hi, hc, hI, he⟩ := t
  refine ⟨i, j, c, hi, hc, hI, fun f g v w ↦ ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul, he]
  exact mul_left_comm _ _ _

/-- Existence of a multiplicity form descends through a comparison of copies. -/
theorem MultiplicityTransfer.exists_form (t : MultiplicityTransfer E F b h I)
    {n : N →ₗ⋆[ℂ] N →ₗ[ℂ] ℂ} (hn : IsMultiplicityForm F h n) :
    ∃ m, IsMultiplicityForm E b m := by
  obtain ⟨i, j, c, hi, hc, _, he⟩ := t
  obtain ⟨p, hp, hfac⟩ := hn
  refine ⟨(c : ℂ)⁻¹ • ((n.comp j).compl₂ j), (p.comp i).compl₂ i, ?_, ?_⟩
  · intro v hv
    exact hp (i v) (fun h ↦ hv (hi (h.trans i.map_zero.symm)))
  · intro f g v w
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    change b (E f v) (E g w) = (c : ℂ)⁻¹ * n (j f) (j g) * p (i v) (i w)
    rw [mul_assoc, ← hfac, he, inv_mul_cancel_left₀ hc']

theorem IsMultiplicityForm.smul {m : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ}
    (hm : IsMultiplicityForm E b m) (z : ℂ) :
    IsMultiplicityForm E (z • b) (z • m) := by
  obtain ⟨p, hp, hfac⟩ := hm
  refine ⟨p, hp, fun f g v w ↦ ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul, hfac, mul_assoc]

/-- On a nonzero type the multiplicity factor of a Hermitian form is Hermitian. -/
theorem IsMultiplicityForm.isSymm [Nontrivial U] {m : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ}
    (hm : IsMultiplicityForm E b m) (hb : b.IsSymm) : m.IsSymm := by
  obtain ⟨p, hp, hfac⟩ := hm
  obtain ⟨v, hv⟩ := exists_ne (0 : U)
  obtain ⟨d, hd, hpd⟩ := hp v hv
  constructor
  intro f g
  have h := hb.eq (E f v) (E g v)
  rw [hfac, hfac, hpd, map_mul] at h
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne')
  simpa using h

variable {M' N' : Type u} [AddCommMonoid M'] [Module ℂ M'] [AddCommMonoid N'] [Module ℂ N']
  {E' : M' →ₗ[ℂ] U →ₗ[ℂ] W} {F' : N' →ₗ[ℂ] V →ₗ[ℂ] X}

/-- A change of realization of the compact intertwiners preserves the factorization. -/
theorem IsMultiplicityForm.reindex {m : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ}
    (hm : IsMultiplicityForm E b m) (e : M ≃ₗ[ℂ] M') (he : ∀ f, E' (e f) = E f) :
    IsMultiplicityForm E' b ((m.comp e.symm.toLinearMap).compl₂ e.symm.toLinearMap) := by
  obtain ⟨p, hp, hf⟩ := hm
  refine ⟨p, hp, fun f g v w ↦ ?_⟩
  have h := hf (e.symm f) (e.symm g) v w
  rw [← he, ← he, e.apply_symm_apply, e.apply_symm_apply] at h
  exact h

/-- The transfer is independent of the realization of the compact intertwiners. -/
theorem MultiplicityTransfer.reindex (t : MultiplicityTransfer E F b h I)
    (e : M ≃ₗ[ℂ] M') (a : N ≃ₗ[ℂ] N')
    (he : ∀ f, E' (e f) = E f) (ha : ∀ f, F' (a f) = F f) :
    MultiplicityTransfer E' F' b h I := by
  obtain ⟨i, j, c, hi, hc, hI, ht⟩ := t
  refine ⟨i, a.toLinearMap.comp (j.comp e.symm.toLinearMap), c, hi, hc, ?_, ?_⟩
  · intro f v
    change F' (a (j (e.symm f))) v ∈ I
    rw [ha]
    exact hI _ _
  intro f g v w
  change h (F' (a (j (e.symm f))) (i v)) (F' (a (j (e.symm g))) (i w)) = _
  rw [ha, ha, ht, ← he, ← he, e.apply_symm_apply, e.apply_symm_apply]

end

variable [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

private theorem index_transfer (m : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ)
    (n : N →ₗ⋆[ℂ] N →ₗ[ℂ] ℂ) (T : Submodule ℂ N) [FiniteDimensional ℂ T]
    (j : M →ₗ[ℂ] N) (hj : ∀ f, j f ∈ T)
    (hp : ∀ s : ℝ, ∀ f, 0 < s * (m f f).re → 0 < s * (n (j f) (j f)).re) :
    inertia m ⊤ ≤ inertia n T := by
  have hs (s : ℝ) : definiteDimensions m ⊤ s ⊆ definiteDimensions n T s := by
    rintro k ⟨a, _, ha⟩
    let g := (j.codRestrict T hj).comp ((⊤ : Submodule ℂ M).subtype.comp a)
    have hg (x) (hx : x ≠ 0) : 0 < s * (n (g x : N) (g x : N)).re :=
      hp s _ (ha x hx)
    refine ⟨g, (injective_iff_map_eq_zero g).mpr ?_, hg⟩
    intro x hx
    by_contra h
    have hpos := hg x h
    simp [hx] at hpos
  exact ⟨csSup_le_csSup' (definiteDimensions_bounded n T 1) (hs 1),
    csSup_le_csSup' (definiteDimensions_bounded n T (-1)) (hs (-1))⟩

/-- Both indices on the Levi multiplicity space occur among the ambient copies
in the bottom layer. The compact type dimensions do not enter these indices. -/
theorem MultiplicityTransfer.indices [Nontrivial U] [FiniteDimensional ℂ N]
    {E : M →ₗ[ℂ] U →ₗ[ℂ] W} {F : N →ₗ[ℂ] V →ₗ[ℂ] X}
    {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {h : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ} {I : Submodule ℂ X}
    (t : MultiplicityTransfer E F b h I)
    {m : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ} {n : N →ₗ⋆[ℂ] N →ₗ[ℂ] ℂ}
    (hm : IsMultiplicityForm E b m) (hn : IsMultiplicityForm F h n) :
    inertia m ⊤ ≤ inertia n (copiesIn F I) ∧ inertia n (copiesIn F I) ≤ inertia n ⊤ := by
  obtain ⟨i, j, c, hi, hc, hj, he⟩ := t
  obtain ⟨p, hp, hmp⟩ := hm
  obtain ⟨q, hq, hnq⟩ := hn
  obtain ⟨v, hv⟩ := exists_ne (0 : U)
  obtain ⟨d, hd, hpd⟩ := hp v hv
  obtain ⟨e, he', hqe⟩ := hq (i v) (fun h ↦ hv (hi (h.trans i.map_zero.symm)))
  have hle : copiesIn F I ≤ ⊤ := le_top
  refine ⟨index_transfer m n (copiesIn F I) j hj ?_,
    inertia_mono (Submodule.inclusion hle) (Submodule.inclusion_injective hle) (fun _ ↦ rfl)⟩
  intro s f hf
  have heq := he f f v v
  rw [hmp, hnq, hpd, hqe] at heq
  have hreal := congrArg Complex.re heq
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_mul, sub_zero] at hreal
  apply (mul_pos_iff_of_pos_right he').mp
  rw [mul_assoc, hreal, mul_left_comm s c, ← mul_assoc s]
  exact mul_pos hc (mul_pos hf hd)

end ClassicalFPP.ABPTV
