import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSurjectiveEvaluation

/-! The actions of the determinant subgroup on a subspace of a
tensor product. The residual representation need not be simple. -/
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
variable {F C m : Type} [AddCommGroup F] [Module ℂ F]
    [Group C] [LieRing m] [LieAlgebra ℂ m] {τ : Representation ℂ C F}
    {d : m →ₗ⁅ℂ⁆ End ℂ F} {i : F →ₗ[ℂ] V ⊗[ℂ] W}

def operations (χ : K →* ℤˣ) (ρ : Representation ℂ K V) (π : g →ₗ⁅ℂ⁆ End ℂ V)
    (Γ : Set (ℤˣ × End ℂ W)) : Set (End ℂ (V ⊗[ℂ] W)) :=
  {A | (∃ k, χ k = 1 ∧ A = (ρ k).rTensor W) ∨
       (∃ X, A = (π X).rTensor W) ∨
       ∃ k a, (χ k,a) ∈ Γ ∧ A = TensorProduct.map (ρ k) a}

theorem stable_iff : Stable χ ρ π Γ S ↔
    ∀ a ∈ operations χ ρ π Γ, ∀ z ∈ S, a z ∈ S := by
  constructor
  · rintro h _ (⟨k,hk,rfl⟩|⟨X,rfl⟩|⟨k,a,hk,rfl⟩)
    · exact h.positive k hk
    · exact h.lie X
    exact h.paired k a hk
  intro h
  exact ⟨fun k hk ↦ h _ (.inl ⟨k,hk,rfl⟩),fun X ↦ h _ (.inr (.inl ⟨X,rfl⟩)),
    fun k a hk ↦ h _ (.inr (.inr ⟨k,a,hk,rfl⟩))⟩

/-- Agreement on the generators, allowing linear combinations and
products on the side from which a generator is lifted. -/
def Lifts (i : F →ₗ[ℂ] V ⊗[ℂ] W) (τ : Representation ℂ C F)
    (d : m →ₗ⁅ℂ⁆ End ℂ F) (O : Set (End ℂ (V ⊗[ℂ] W))) :=
  ∀ a ∈ O, ∃ b ∈ jointActionAlgebra τ d, ∀ v, a (i v) = i (b v)

def Descends (i : F →ₗ[ℂ] V ⊗[ℂ] W) (τ : Representation ℂ C F)
    (d : m →ₗ⁅ℂ⁆ End ℂ F) (O : Set (End ℂ (V ⊗[ℂ] W))) :=
  ∀ b ∈ Set.range τ ∪ Set.range d, ∃ a ∈ Algebra.adjoin ℂ O, ∀ v, i (b v) = a (i v)

theorem stable_adjoin {L : Type} [AddCommGroup L] [Module ℂ L]
    {D : Submodule ℂ L} {O : Set (End ℂ L)}
    (h : ∀ a ∈ O, ∀ v ∈ D, a v ∈ D) :
    ∀ a ∈ Algebra.adjoin ℂ O, ∀ v ∈ D, a v ∈ D := by
  intro a ha
  refine Algebra.adjoin_induction (p := fun b _ ↦ ∀ v ∈ D, b v ∈ D) h ?_ ?_ ?_ ha
  · intro c v hv
    rw [Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,End.one_apply]
    exact D.smul_mem c hv
  · exact fun _ _ _ _ ha hb v hv ↦ D.add_mem (ha v hv) (hb v hv)
  exact fun _ _ _ _ ha hb v hv ↦ ha _ (hb v hv)

theorem Lifts.stable_map (hl : Lifts i τ d (operations χ ρ π Γ))
    (D : Subrepresentation τ)
    (hD : ∀ X v, v ∈ D.toSubmodule → d X v ∈ D.toSubmodule) :
    Stable χ ρ π Γ (D.toSubmodule.map i) := by
  have h : ∀ a ∈ Set.range τ ∪ Set.range d, ∀ v ∈ D.toSubmodule, a v ∈ D.toSubmodule := by
    rintro _ (⟨k,rfl⟩|⟨X,rfl⟩)
    · exact D.apply_mem_toSubmodule k
    exact hD X
  apply stable_iff.mpr
  rintro a ha _ ⟨v,hv,rfl⟩
  obtain ⟨b,hb,e⟩ := hl a ha
  exact ⟨b v,stable_adjoin h b hb v hv,(e v).symm⟩

theorem Lifts.stable_range (hl : Lifts i τ d (operations χ ρ π Γ)) :
    Stable χ ρ π Γ i.range := by
  apply stable_iff.mpr
  rintro a ha _ ⟨v,rfl⟩
  obtain ⟨b,_,e⟩ := hl a ha
  exact ⟨b v,(e v).symm⟩

theorem Descends.stable_comap (hl : Descends i τ d (operations χ ρ π Γ))
    (h : Stable χ ρ π Γ S) :
    ∀ b ∈ Set.range τ ∪ Set.range d, ∀ v ∈ S.comap i, b v ∈ S.comap i := by
  intro b hb v hv
  obtain ⟨a,ha,e⟩ := hl b hb
  rw [Submodule.mem_comap,e]
  exact stable_adjoin (stable_iff.mp h) a ha _ hv

end ClassicalFPP.SectionSeven.ParityTensor
