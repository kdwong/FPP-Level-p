import ClassicalFPP.SectionSevenCharacter

/-! The Clifford sign criterion is invariant under equivalence. -/

noncomputable section
open scoped Classical TensorProduct
open Module
set_option autoImplicit false
set_option maxHeartbeats 540000

namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {X Y W : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

theorem AxisSpin.transfer [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    {β : Representation ℂ (Signs c) X} {γ : Representation ℂ (Signs c) Y}
    (h : AxisSpin d β) (f : Y ≃ₗ[ℂ] X) (hf : ∀ s y, f (γ s y) = β s (f y)) :
    AxisSpin d γ where
  size := h.size
  residual := h.residual
  dimension := by rw [f.finrank_eq, h.dimension]
  single ho i := by
    obtain ⟨T,hT⟩ := h.single ho i
    refine ⟨(f.trans T).trans f.symm, fun s y ↦ ?_⟩
    apply f.injective
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, map_smul, hf, hT]
  double he hc i j hij := by
    obtain ⟨T,hT⟩ := h.double he hc i j hij
    refine ⟨(f.trans T).trans f.symm, fun s y ↦ ?_⟩
    apply f.injective
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, map_smul, hf, hT]
  volume he hc := by
    obtain ⟨z,hz⟩ := h.volume he hc
    refine ⟨z,LinearMap.ext fun y ↦ f.injective ?_⟩
    change f (γ (allMinus hc) y) = f (z • y)
    rw [map_smul, hf, hz]
    rfl

end ClassicalFPP.SectionSeven
