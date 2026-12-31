import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneParityEvaluation

/-! Invariant subspaces of the linear block are determined by evaluation. -/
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

theorem Full.stable_le_of_evaluation (h : Full U δ)
    (hB : Stable ψ σ δ Γ B) (hB' : Stable ψ σ δ Γ B')
    (e : Y →ₗ[ℂ] V) (he : Preserves U.op T.op e)
    (ho : Function.Surjective e) (ht : BothSigns T.op)
    (hp : B.map (e.rTensor W) ≤ B'.map (e.rTensor W)) : B ≤ B' := by
  obtain ⟨r,R,cov⟩ := h.reversal
  obtain ⟨a,ha,ea⟩ := section_of_evaluation T.square U.square e he ho
  refine le_trans ?_ (transfer_back_le U.square T.square ht B')
  intro y hy u hu v hv
  have h₁ := hB.all_even U R h.simple h.scalar cov h.invariant (a.comp u)
    (fun z ↦ (ha (u z)).trans (congrArg a (hu z))) y hy
  have h₂ : u.rTensor W y ∈ B.map (e.rTensor W) := by
    refine ⟨_,h₁,?_⟩
    rw [← LinearMap.rTensor_comp_apply,← LinearMap.comp_assoc,ea,LinearMap.id_comp]
  obtain ⟨t,ht',he'⟩ := hp h₂
  rw [← he',← LinearMap.rTensor_comp_apply]
  exact hB'.all_even U R h.simple h.scalar cov h.invariant _
    (fun z ↦ (hv (e z)).trans (congrArg v (he z))) t ht'

#print axioms Full.stable_le_of_evaluation
end ClassicalFPP.SectionSeven.ParityTensor
