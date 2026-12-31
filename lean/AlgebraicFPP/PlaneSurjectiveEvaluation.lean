import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneParityEvaluation

/-! Evaluation on the full product of linear groups. -/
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

/-- Surjectivity of the full linear evaluation follows from
equivariance on the small Levi and nonvanishing at one point. -/
theorem Full.evaluation_onto (h : Full T π) (e : Y →ₗ[ℂ] V)
    (hn : ∃ y, e y ≠ 0)
    (hk : ∀ k, ∃ a : End ℂ Y, ∀ y, ρ k (e y) = e (a y))
    (hl : ∀ X, ∃ a : End ℂ Y, ∀ y, π X (e y) = e (a y)) :
    Function.Surjective e := by
  let U : Subrepresentation ρ := ⟨e.range,by
    rintro k _ ⟨y,rfl⟩
    obtain ⟨a,ha⟩ := hk k
    exact ⟨a y,(ha y).symm⟩⟩
  have hu : ∀ X v, v ∈ U.toSubmodule → π X v ∈ U.toSubmodule := by
    rintro X _ ⟨y,rfl⟩
    obtain ⟨a,ha⟩ := hl X
    exact ⟨a y,(ha y).symm⟩
  rcases h.simple.2 U hu with hb|ht
  · obtain ⟨y,hy⟩ := hn
    have hmem : e y ∈ U.toSubmodule := ⟨y,rfl⟩
    rw [hb] at hmem
    exact (hy hmem).elim
  exact LinearMap.range_eq_top.mp (congrArg Subrepresentation.toSubmodule ht)

theorem Full.grouped (h : Full T π) (h' : Full U δ)
    (hS : SimplePart χ ρ π Γ S) (hB : Stable ψ σ δ Γ B) (hne : B ≠ ⊥)
    (e : Y →ₗ[ℂ] V) (he : Preserves U.op T.op e)
    (hk : ∀ k, ∃ a : End ℂ Y, ∀ y, ρ k (e y) = e (a y))
    (hl : ∀ X, ∃ a : End ℂ Y, ∀ y, π X (e y) = e (a y))
    (hn : ∃ y, e y ≠ 0)
    (hp : ∀ z ∈ B, e.rTensor W z ∈ S) :
    SimplePart ψ σ δ Γ B :=
  (h.grouped_evaluation h' hS hB hne e he (h.evaluation_onto e hn hk hl) hp).2

#print axioms Full.grouped
end ClassicalFPP.SectionSeven.ParityTensor
