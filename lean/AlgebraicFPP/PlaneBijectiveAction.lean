import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneParityCriterion

/-! Transfer of simplicity by evaluation with a scalar shift. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false


namespace ClassicalFPP.SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K H V W g m : Type} [Group K] [Group H] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {π : Representation ℂ K V} {σ : Representation ℂ H W}
    {d : g →ₗ⁅ℂ⁆ End ℂ V} {δ : m →ₗ⁅ℂ⁆ End ℂ W}

theorem JointlyIrreducible.of_bijective (hw : JointlyIrreducible σ δ)
    (e : V →ₗ[ℂ] W) (he : Function.Bijective e)
    (hk : ∀ h, ∃ k, ∀ v, σ h (e v) = e (π k v))
    (hd : ∀ X, ∃ Y c, ∀ v, e (d Y v) = δ X (e v) + (c : ℂ) • e v) :
    JointlyIrreducible π d := by
  let _ : Nontrivial W := hw.1
  refine ⟨he.2.nontrivial,?_⟩
  intro S hS
  let B : Subrepresentation σ :=
    ⟨S.toSubmodule.map e,by
      rintro h _ ⟨v,hv,rfl⟩
      obtain ⟨k,hk⟩ := hk h
      exact ⟨_,S.apply_mem_toSubmodule k hv,(hk v).symm⟩⟩
  have hB : ∀ X w, w ∈ B.toSubmodule → δ X w ∈ B.toSubmodule := by
    rintro X _ ⟨v,hv,rfl⟩
    obtain ⟨Y,c,hy⟩ := hd X
    exact ⟨_,S.toSubmodule.sub_mem (hS Y v hv) (S.toSubmodule.smul_mem c hv),by
      rw [map_sub,map_smul,hy,add_sub_cancel_right]⟩
  rcases hw.2 B hB with h|h
  · left
    apply Subrepresentation.toSubmodule_injective
    apply Submodule.map_injective_of_injective he.1
    exact (congrArg Subrepresentation.toSubmodule h).trans (Submodule.map_bot e).symm
  right
  apply Subrepresentation.toSubmodule_injective
  apply Submodule.map_injective_of_injective he.1
  exact (congrArg Subrepresentation.toSubmodule h).trans
    ((Submodule.map_top e).trans (LinearMap.range_eq_top.mpr he.2)).symm

#print axioms JointlyIrreducible.of_bijective
end ClassicalFPP.SectionSeven
