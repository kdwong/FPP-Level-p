import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneParitySimple

/-! Evaluation at the identity for grouping equal exponents.
One evaluation suffices, although it need not be injective. -/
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

/-- An equivariant linear section for the two orientation involutions.
No equivariance for either general linear group is asserted. -/
theorem section_of_evaluation (hs : s * s = 1) (ht : t * t = 1)
    (e : Y →ₗ[ℂ] V) (he : Preserves t s e) (ho : Function.Surjective e) :
    ∃ b : V →ₗ[ℂ] Y, Preserves s t b ∧ e.comp b = LinearMap.id := by
  obtain ⟨a,ha⟩ := e.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ho)
  have h₁ (v) : s (s v) = v := LinearMap.congr_fun hs v
  have h₂ (w) : t (t w) = w := LinearMap.congr_fun ht w
  have h₃ (v) : e (a v) = v := LinearMap.congr_fun ha v
  refine ⟨(2 : ℂ)⁻¹ • (a + t.comp (a.comp s)), ?_, ?_⟩
  · intro v
    simp only [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,
      map_smul,map_add,h₁,h₂,add_comm]
  apply LinearMap.ext
  intro v
  simp only [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,
    map_smul,map_add,← he (a (s v)),h₃,h₁,LinearMap.id_apply]
  rw [← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem transfer_evaluation_le (e : Y →ₗ[ℂ] V) (he : Preserves U.op T.op e)
    (ho : Function.Surjective e) (hp : ∀ z ∈ B, e.rTensor W z ∈ S) :
    transfer T.op U.op B ≤ S := by
  obtain ⟨b,hb,h⟩ := section_of_evaluation T.square U.square e he ho
  intro v hv
  have h₁ := hp _ (hv b hb)
  rwa [← LinearMap.rTensor_comp_apply,h,LinearMap.rTensor_id,LinearMap.id_apply] at h₁

/-- The induction of a selected summand is simple if it is nonzero,
stable, and evaluation has values in that summand. Surjectivity here
concerns the full linear induction before any determinant restriction. -/
theorem Full.grouped_evaluation (h : Full T π) (h' : Full U δ)
    (hS : SimplePart χ ρ π Γ S) (hB : Stable ψ σ δ Γ B) (hne : B ≠ ⊥)
    (e : Y →ₗ[ℂ] V) (he : Preserves U.op T.op e)
    (ho : Function.Surjective e) (hp : ∀ z ∈ B, e.rTensor W z ∈ S) :
    B = transfer U.op T.op S ∧ SimplePart ψ σ δ Γ B := by
  have f := h'.back h hB
  rcases hS.2.2 _ (transfer_evaluation_le e he ho hp) (h'.change h hB) with hz|hs
  · rw [hz,h.zero h'] at f
    exact (hne f.symm).elim
  rw [hs] at f
  exact ⟨f.symm,f ▸ h.grouping h' hS⟩

#print axioms Full.grouped_evaluation
end ClassicalFPP.SectionSeven.ParityTensor
