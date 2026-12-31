import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEvaluatedSubspace
import AlgebraicFPP.PlaneParityCriterion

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

theorem image_of_positive (D : Subrepresentation τ)
    (hD : ∀ z v, v ∈ D.toSubmodule → π₀ z v ∈ D.toSubmodule)
    (hp : ∀ h, ψ h = 1 → ∃ c, ∀ x, (σ h).rTensor W (f x) = f (τ c x))
    (hd : ∀ z, ∃ x, ∀ v, (δ z).rTensor W (f v) = f (π₀ x v)) :
    Stable ψ σ δ ∅ (D.toSubmodule.map f) := by
  constructor
  · rintro h hh _ ⟨v,hv,rfl⟩
    obtain ⟨c,hc⟩ := hp h hh
    exact ⟨τ c v,D.apply_mem_toSubmodule c hv,(hc _).symm⟩
  · rintro z _ ⟨v,hv,rfl⟩
    obtain ⟨x,hx⟩ := hd z
    exact ⟨_,hD x v hv,(hx _).symm⟩
  · simp

theorem image_of_simple (hs : JointlyIrreducible γ δ₀) (D : Subrepresentation τ)
    (hD : ∀ z v, v ∈ D.toSubmodule → π₀ z v ∈ D.toSubmodule)
    (hk : ∀ c, ∃ j, ∀ v, γ c (e v) = e (τ j v))
    (ha : ∀ x, ∃ z, ∃ a : ℂ, ∀ v, δ₀ x (e v) = e (π₀ z v) - a • e v)
    (he : ∀ v, (∀ j, e (τ j v) = 0) → v = 0) :
    D = ⊥ ∨ D.toSubmodule.map e = ⊤ := by
  let L : Subrepresentation γ := ⟨D.toSubmodule.map e,by
    rintro c _ ⟨v,hv,rfl⟩
    obtain ⟨j,hj⟩ := hk c
    exact ⟨τ j v,D.apply_mem_toSubmodule j hv,(hj _).symm⟩⟩
  have hl : ∀ z v, v ∈ L.toSubmodule → δ₀ z v ∈ L.toSubmodule := by
    rintro z _ ⟨v,hv,rfl⟩
    obtain ⟨x,a,hx⟩ := ha z
    rw [hx]
    exact L.toSubmodule.sub_mem ⟨_,hD x v hv,rfl⟩ (L.toSubmodule.smul_mem a ⟨_,hv,rfl⟩)
  rcases hs.2 L hl with h|h
  · left
    refine bot_unique ?_
    intro v hv
    suffices v = 0 by rw [this];exact (⊥ : Subrepresentation τ).toSubmodule.zero_mem
    apply he
    intro j
    have ht : e (τ j v) ∈ L.toSubmodule := ⟨_,D.apply_mem_toSubmodule j hv,rfl⟩
    rw [h] at ht
    exact ht
  right
  exact congrArg Subrepresentation.toSubmodule h

#print axioms image_of_simple
end ClassicalFPP.SectionSeven.ParityTensor
