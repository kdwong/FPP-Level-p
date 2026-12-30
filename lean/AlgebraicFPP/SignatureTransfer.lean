import SharedGK.MultiplicitySpaces.MultiplicityIsotypic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Transfer of signed vectors by the inequalities of Theorem 2.3. -/

noncomputable section
open Module Langlands.RealCoveringGroups Langlands.HarishChandra
open Representation.IntertwiningMap (toLinearMapl)
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 400000

variable {K U W : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U]
  {τ : Representation ℂ K U} {X : Representation ℂ K W}
  {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
  {m : τ.IntertwiningMap X →ₗ⋆[ℂ] τ.IntertwiningMap X →ₗ[ℂ] ℂ}

/-- A vector of prescribed strict sign in an isotypic subspace gives a
single copy of the type with that sign. Neither form needs to be
nondegenerate. -/
theorem IsMultiplicityForm.signed_copy_of_isotypic
    (hm : IsMultiplicityForm (toLinearMapl τ X) b m) (s : ℝ)
    (h : ∃ x ∈ isotypic τ X, 0 < s * (b x x).re) :
    ∃ f, 0 < s * (m f f).re := by
  classical
  obtain ⟨p, hp, he⟩ := hm
  obtain ⟨u, hu⟩ := orthonormal_basis_of_positive_reference p hp
  obtain ⟨x, ⟨t, rfl⟩, hx⟩ := h
  obtain ⟨a, ha⟩ := TensorProduct.eq_repr_basis_right u t
  have ht : ∑ i, a i ⊗ₜ[ℂ] u i = t := by
    rw [a.sum_fintype _ (by intro i; simp only [TensorProduct.zero_tmul])] at ha
    exact ha
  rw [← ht, map_sum] at hx
  change 0 < s * (b (∑ i, toLinearMapl τ X (a i) (u i))
    (∑ i, toLinearMapl τ X (a i) (u i))).re at hx
  simp only [map_sum, LinearMap.sum_apply, he, hu, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Complex.re_sum, Finset.mul_sum] at hx
  by_contra! hn
  exact hx.not_ge (Finset.sum_nonpos (fun i _ ↦ hn (a i)))

variable [Nontrivial U] [FiniteDimensional ℂ (τ.IntertwiningMap X)]

/-- The sign of a vector occurs in the isotypic component exactly when
the corresponding index on the space of copies is positive. -/
theorem IsMultiplicityForm.signed_isotypic_iff
    (hm : IsMultiplicityForm (toLinearMapl τ X) b m) (s : ℝ) :
    0 < sSup (definiteDimensions m ⊤ s) ↔ ∃ x ∈ isotypic τ X, 0 < s * (b x x).re := by
  constructor
  · intro h
    have ht : (⊤ : Submodule ℂ (τ.IntertwiningMap X)) ≤ copiesIn (toLinearMapl τ X) ⊤ := by
      intro f _ v
      exact Submodule.mem_top
    simpa using hm.exists_signed_vector ⊤ ⊤ ht s h
  · intro h
    obtain ⟨f, hf⟩ := hm.signed_copy_of_isotypic s h
    exact (definiteIndex_pos_iff m ⊤ s).mpr ⟨f, Submodule.mem_top, hf⟩

variable {L V Z : Type} [Group L] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [Nontrivial V]
  {δ : Representation ℂ L V} {Y : Representation ℂ L Z}
  {H : Z →ₗ⋆[ℂ] Z →ₗ[ℂ] ℂ} {I : Submodule ℂ Z}

/-- Equation (1) transfers a negative vector into the image of the bottom
layer, in the indicated isotypic component of the actual quotient. -/
theorem MultiplicityInequalities.negative_in_layer
    (cmp : MultiplicityInequalities (toLinearMapl τ X) (toLinearMapl δ Y) b H I)
    (h : ∃ x ∈ isotypic τ X, (b x x).re < 0) :
    ∃ z ∈ I ⊓ isotypic δ Y, (H z z).re < 0 := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, hcmp⟩ := cmp
  have hneg : 0 < (inertia m ⊤).2 := (hm.signed_isotypic_iff (-1)).mpr (by simpa using h)
  exact hn.negative_in_layer I (hneg.trans_le (hcmp m n hm hn).2.2.1.2)

/-- The same transfer applies to the positive sign, with the same
normalization of the invariant forms. -/
theorem MultiplicityInequalities.positive_in_layer
    (cmp : MultiplicityInequalities (toLinearMapl τ X) (toLinearMapl δ Y) b H I)
    (h : ∃ x ∈ isotypic τ X, 0 < (b x x).re) :
    ∃ z ∈ I ⊓ isotypic δ Y, 0 < (H z z).re := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, hcmp⟩ := cmp
  have hpos : 0 < (inertia m ⊤).1 := (hm.signed_isotypic_iff 1).mpr (by simpa using h)
  have hi : 0 < (inertia n (copiesIn (toLinearMapl δ Y) I)).1 :=
    hpos.trans_le (hcmp m n hm hn).2.2.1.1
  simpa using hn.exists_signed_vector _ I le_rfl 1 hi

/-- If the target part of the bottom layer is positive on nonzero
vectors, then no source vector in the matched isotypic subspace has
negative norm. This is the implication used under Hypothesis 2.2. -/
theorem MultiplicityInequalities.nonnegative_of_positive_layer
    (cmp : MultiplicityInequalities (toLinearMapl τ X) (toLinearMapl δ Y) b H I)
    (hp : ∀ z ∈ I ⊓ isotypic δ Y, z ≠ 0 → 0 < (H z z).re) :
    ∀ x ∈ isotypic τ X, 0 ≤ (b x x).re := by
  intro x hx
  by_contra! hn
  obtain ⟨z, hz, hz'⟩ := cmp.negative_in_layer ⟨x, hx, hn⟩
  have hne : z ≠ 0 := by
    intro h
    simp [h] at hz'
  exact hz'.not_ge (hp z hz hne).le

end ClassicalFPP.ABPTV
