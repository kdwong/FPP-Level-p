import SharedGK.MultiplicitySpaces.MultiplicitySpaces
import ClassicalFPP.IsotypicRestriction
import Mathlib.LinearAlgebra.Projection

/-! The part of an isotypic subspace lying in a fixed subrepresentation. -/

noncomputable section
open Representation Langlands.RealCoveringGroups Langlands.HarishChandra
open Representation.IntertwiningMap (toLinearMapl)
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 400000

variable {G U V : Type} [Group G] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  (τ : Representation ℂ G U) (X : Representation ℂ G V)

private theorem exists_equivariant_retraction [IsSemisimpleRepresentation X]
    (I : Subrepresentation X) :
    ∃ p : X.IntertwiningMap X, (∀ x, p x ∈ I.toSubmodule) ∧
      ∀ x ∈ I.toSubmodule, p x = x := by
  obtain ⟨J, hJ⟩ := exists_isCompl I
  have hc : IsCompl I.toSubmodule J.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hJ.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hJ.sup_eq_top)⟩
  let p := I.toSubmodule.projection J.toSubmodule hc
  have hp (k : G) : p.comp (X k) = (X k).comp p := by
    apply LinearMap.ext
    intro x
    have hx : x ∈ I.toSubmodule ⊔ J.toSubmodule := by rw [hc.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    change p (X k (y + z)) = X k (p (y + z))
    have hl (a : V) (ha : a ∈ I.toSubmodule) : p a = a :=
      Submodule.projection_apply_of_mem_left hc ha
    have hr (a : V) (ha : a ∈ J.toSubmodule) : p a = 0 :=
      Submodule.projection_apply_of_mem_right hc ha
    rw [map_add, map_add, hl _ (I.apply_mem_toSubmodule k hy), hr _ (J.apply_mem_toSubmodule k hz),
      map_add, hl y hy, hr z hz, add_zero, add_zero]
  exact ⟨⟨p, hp⟩, fun x ↦ Submodule.projection_apply_mem hc x,
    fun _ hx ↦ Submodule.projection_apply_of_mem_left hc hx⟩

/-- In a semisimple representation, the sum of all copies of a compact type
contained in a subrepresentation is its intersection with the isotypic
space in the ambient representation. -/
theorem copiesIn_evaluation_range [IsSemisimpleRepresentation X] (I : Subrepresentation X) :
    let E := toLinearMapl τ X
    (TensorProduct.lift (E.comp (copiesIn E I.toSubmodule).subtype)).range =
      I.toSubmodule ⊓ isotypic τ X := by
  intro E
  let S := copiesIn E I.toSubmodule
  let A := TensorProduct.lift (E.comp S.subtype)
  obtain ⟨p, hp, hfix⟩ := exists_equivariant_retraction X I
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    change A w ∈ I.toSubmodule ⊓ isotypic τ X
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add s t hs ht => rw [map_add]; exact Submodule.add_mem _ hs ht
    | tmul f u => exact ⟨f.property u, ⟨(f : τ.IntertwiningMap X) ⊗ₜ[ℂ] u, rfl⟩⟩
  · have h (w : τ.IntertwiningMap X ⊗[ℂ] U) :
        p (multiplicityEvaluation τ X w) ∈ A.range := by
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
      | add s t hs ht => rw [map_add, map_add]; exact Submodule.add_mem _ hs ht
      | tmul f u =>
        let q : S := ⟨p.comp f, fun v ↦ hp (f v)⟩
        exact ⟨q ⊗ₜ[ℂ] u, rfl⟩
    rintro _ ⟨hx, w, rfl⟩
    have hw := h w
    rw [hfix _ hx] at hw
    exact hw

end ClassicalFPP.ABPTV
