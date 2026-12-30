import SharedGK.Modules.Basic
import ClassicalFPP.IsotypicProjection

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

/-- A single nonzero component of the differentiated action covers
the whole detecting isotypic space when its multiplicity is one. -/
theorem direction_onto (D : δ.IntertwiningMap π)
    (hm : Module.finrank ℂ (τ.IntertwiningMap π) = 1)
    (hn : ∃ x : isotypic τ δ, D x.val ≠ 0) :
    ∀ v ∈ isotypic τ π, ∃ x ∈ isotypic τ δ, D x = v := by
  obtain ⟨⟨x,hx⟩,hne⟩ := hn
  have h : ∃ f : τ.IntertwiningMap δ, D.comp f ≠ 0 := by
    by_contra! h
    apply hne
    clear hne
    change D x = 0
    obtain ⟨z,rfl⟩ := hx
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z y hz hy => simp only [map_add, hz, hy, add_zero]
    | tmul f u =>
      change D.comp f u = 0
      rw [h f]
      rfl
  obtain ⟨f,hf⟩ := h
  rw [isotypic_eq_range_of_multiplicity_one τ π (D.comp f) hf hm]
  rintro _ ⟨u,rfl⟩
  exact ⟨f u,⟨f ⊗ₜ[ℂ] u,rfl⟩,rfl⟩

end ClassicalFPP.SectionThree
