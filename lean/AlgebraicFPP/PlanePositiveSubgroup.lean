import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveImages

/-! Irreducibility from the action of the positive linear subgroup alone. -/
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

namespace ClassicalFPP.SectionSeven.ParityTensor
variable {V Y W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W] {s : End ℂ V} {t : End ℂ Y}


attribute [local instance 100] LieRing.ofAssociativeRing
variable {K H g l : Type} [Group K] [Group H] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {χ : K →* ℤˣ} {ψ : H →* ℤˣ}
    {ρ : Representation ℂ K V} {σ : Representation ℂ H Y}
    {π : g →ₗ⁅ℂ⁆ End ℂ V} {δ : l →ₗ⁅ℂ⁆ End ℂ Y}
    {Γ : Set (ℤˣ × End ℂ W)}


variable {T : Orientation χ ρ} {U : Orientation ψ σ}
    {S : Submodule ℂ (V ⊗[ℂ] W)} {B : Submodule ℂ (Y ⊗[ℂ] W)}

variable {B' : Submodule ℂ (Y ⊗[ℂ] W)}


variable {X E C J m n : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup E] [Module ℂ E]
    [Group C] [Group J] [LieRing m] [LieAlgebra ℂ m] [LieRing n] [LieAlgebra ℂ n]
    {τ : Representation ℂ J E} {π₀ : n →ₗ⁅ℂ⁆ End ℂ E}
    {γ : Representation ℂ C X} {δ₀ : m →ₗ⁅ℂ⁆ End ℂ X}
    {e : E →ₗ[ℂ] X} {i : X →ₗ[ℂ] V ⊗[ℂ] W} {f : E →ₗ[ℂ] Y ⊗[ℂ] W}

theorem positive_subgroup_simple [Nontrivial E] (hs : JointlyIrreducible γ δ₀)
    (hk : ∀ c, ∃ j, ∀ v, γ c (e v) = e (τ j v))
    (ha : ∀ x, ∃ z, ∃ a : ℂ, ∀ v, δ₀ x (e v) = e (π₀ z v) - a • e v)
    (he : ∀ v, (∀ j, e (τ j v) = 0) → v = 0)
    (hf : Function.Injective f)
    (hp : ∀ h, ψ h = 1 → ∃ c, ∀ x, (σ h).rTensor W (f x) = f (τ c x))
    (hd : ∀ z, ∃ x, ∀ v, (δ z).rTensor W (f v) = f (π₀ x v))
    (hb : Full U δ) (ht : BothSigns T.op)
    (ε : Y →ₗ[ℂ] V) (hε : Preserves U.op T.op ε) (ho : Function.Surjective ε)
    (h : ∀ v, ε.rTensor W (f v) = i (e v)) : JointlyIrreducible τ π₀ := by
  refine ⟨inferInstance,?_⟩
  intro D hD
  rcases image_of_simple hs D hD hk ha he with h₀|h₀
  · exact .inl h₀
  right
  apply Subrepresentation.toSubmodule_injective
  apply Submodule.map_injective_of_injective hf
  refine le_antisymm (Submodule.map_mono le_top) ?_
  refine hb.stable_le_of_evaluation (image_of_positive ⊤ (π₀ := π₀) (by intros; trivial)
    hp hd) (image_of_positive D hD hp hd) ε hε ho ht ?_
  rintro _ ⟨_,⟨v,_,rfl⟩,rfl⟩
  obtain ⟨z,hz,ez⟩ : e v ∈ D.toSubmodule.map e := by rw [h₀];trivial
  exact ⟨_,⟨z,hz,rfl⟩,by rw [h,h,ez]⟩

#print axioms positive_subgroup_simple
end ClassicalFPP.SectionSeven.ParityTensor
