import SharedGK.Modules.Basic
import AlgebraicFPP.MultiplicityOneDirection
import ClassicalFPP.CompactTransition

noncomputable section
open Representation
open scoped TensorProduct
set_option autoImplicit false
namespace ClassicalFPP.SectionThree

variable {K E T F V W : Type*} [Group K]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup T] [Module ℂ T]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (τ : Representation ℂ K T) (δ : Representation ℂ K E)
  (π : Representation ℂ K V) (π' : Representation ℂ K W)

/-- Lemma 3.7. After the compact normalization, the intertwiner takes
the two Lie actions into one another. The two fibre equations are the
identities of Lemma 3.6 restricted to the τ-isotypic space of 𝔭 ⊗ U. -/
theorem lemma37
    (D : δ.IntertwiningMap π) (D' : δ.IntertwiningMap π')
    (A : V →ₗ[ℂ] W) (e : π.Equiv π')
    (ev : V →ₗ[ℂ] F) (ev' : W →ₗ[ℂ] F)
    (he : ∀ v, ev' (e v) = ev v) (hs : ∀ w, (∀ k, ev' (π' k w) = 0) → w = 0)
    (hm : Module.finrank ℂ (τ.IntertwiningMap π) = 1)
    (hA : ∀ x, A (D x) = D' x)
    (u κ : ℂ) (φ : E →ₗ[ℂ] F) (hφ : ∃ x : isotypic τ δ, φ x.val ≠ 0)
    (hplus : ∀ x ∈ isotypic τ δ, ev (D x) = (u + κ) • φ x)
    (hminus : ∀ x ∈ isotypic τ δ, ev' (D' x) = (u - κ) • φ x)
    (hreg : u + κ ≠ 0) :
    ∀ v ∈ isotypic τ π, A v = ((u - κ) / (u + κ)) • e v := by
  have hn : ∃ x : isotypic τ δ, D x.val ≠ 0 := by
    obtain ⟨x,hx⟩ := hφ
    refine ⟨x, fun hz ↦ smul_ne_zero hreg hx ?_⟩
    rw [← hplus x.val x.property, hz, map_zero]
  intro v hv
  obtain ⟨x,hx,rfl⟩ := direction_onto τ δ π D hm hn v hv
  rw [hA]
  apply sub_eq_zero.mp
  apply hs
  intro k
  have hx' : δ k x ∈ isotypic τ δ := (isotypicSubrepresentation τ δ).apply_mem_toSubmodule k hx
  have hed : π' k (e (D x)) = e (D (δ k x)) :=
    (e.toIntertwiningMap.isIntertwining _ _ k (D x)).symm.trans
      (congrArg e (D.isIntertwining _ _ k x).symm)
  rw [map_sub, map_smul, hed, ← D'.isIntertwining, map_sub, map_smul, he,
    hminus _ hx', hplus _ hx', smul_smul, div_mul_cancel₀ _ hreg, sub_self]

end ClassicalFPP.SectionThree
