import SharedGK.MultiplicitySpaces.MultiplicitySpaces

/-! Signed vectors in compact types and in the bottom layer (§2.1). -/

noncomputable section
open Langlands.RealCoveringGroups Langlands.HarishChandra
open Representation.IntertwiningMap (toLinearMapl)
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false

variable {K U W : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W] [Nontrivial U]
  {τ : Representation ℂ K U} {X : Representation ℂ K W}
  {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
  {m : τ.IntertwiningMap X →ₗ⋆[ℂ] τ.IntertwiningMap X →ₗ[ℂ] ℂ}

/-- A nonzero signed index on a subspace of copies gives a vector of the
same sign in the indicated part of the isotypic component. -/
theorem IsMultiplicityForm.exists_signed_vector
    (hm : IsMultiplicityForm (toLinearMapl τ X) b m)
    (S : Submodule ℂ (τ.IntertwiningMap X)) (I : Submodule ℂ W)
    (hI : S ≤ copiesIn (toLinearMapl τ X) I) (s : ℝ)
    (h : 0 < sSup (definiteDimensions m S s)) :
    ∃ w ∈ I ⊓ isotypic τ X, 0 < s * (b w w).re := by
  obtain ⟨d, ⟨f, _, hf⟩, hd⟩ : ∃ d ∈ definiteDimensions m S s, 0 < d := by
    by_contra! hn
    apply h.not_ge
    apply csSup_le'
    intro d hd
    exact hn d hd
  let x : Fin d → ℂ := fun _ ↦ 1
  have hx : x ≠ 0 := fun hx ↦ one_ne_zero (congrFun hx ⟨0, hd⟩)
  obtain ⟨p, hp, he⟩ := hm
  obtain ⟨v, hv⟩ := exists_ne (0 : U)
  obtain ⟨a, ha, hpa⟩ := hp v hv
  refine ⟨toLinearMapl τ X (f x) v,
    ⟨hI (f x).property v, ⟨(f x : τ.IntertwiningMap X) ⊗ₜ[ℂ] v, rfl⟩⟩, ?_⟩
  rw [he, hpa, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, ← mul_assoc]
  exact mul_pos (hf x hx) ha

/-- A negative copy in the image of the bottom layer yields a negative
vector in that very image. -/
theorem IsMultiplicityForm.negative_in_layer
    (hm : IsMultiplicityForm (toLinearMapl τ X) b m) (I : Submodule ℂ W)
    (h : 0 < (inertia m (copiesIn (toLinearMapl τ X) I)).2) :
    ∃ w ∈ I ⊓ isotypic τ X, (b w w).re < 0 := by
  simpa using hm.exists_signed_vector _ I le_rfl (-1) h

/-- The implication following the definition of the signature in §2.1. -/
theorem IsMultiplicityForm.negative_in_isotypic
    (hm : IsMultiplicityForm (toLinearMapl τ X) b m) (h : 0 < (inertia m ⊤).2) :
    ∃ w ∈ isotypic τ X, (b w w).re < 0 := by
  have hI : (⊤ : Submodule ℂ (τ.IntertwiningMap X)) ≤ copiesIn (toLinearMapl τ X) ⊤ :=
    by
      intro f _ v
      exact Submodule.mem_top
  simpa using hm.exists_signed_vector ⊤ ⊤ hI (-1) h

end ClassicalFPP.ABPTV
