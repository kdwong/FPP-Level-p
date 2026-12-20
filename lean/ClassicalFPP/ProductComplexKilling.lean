import ClassicalFPP.SectionFiveMinusculeCartan

/-! Nondegeneracy of the Killing form on a product of complex Lie algebras. -/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open LieAlgebra

namespace ClassicalFPP

variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieRing M] [LieAlgebra ℂ M]
  [FiniteDimensional ℂ L] [FiniteDimensional ℂ M]

theorem killingForm_complexProd_apply (x y : L × M) :
    killingForm ℂ (L × M) x y =
      killingForm ℂ L x.1 y.1 + killingForm ℂ M x.2 y.2 := by
  simp only [killingForm_apply_apply]
  change LinearMap.trace ℂ (L × M)
      ((LieAlgebra.ad ℂ L x.1 ∘ₗ LieAlgebra.ad ℂ L y.1).prodMap
        (LieAlgebra.ad ℂ M x.2 ∘ₗ LieAlgebra.ad ℂ M y.2)) = _
  rw [LinearMap.trace_prodMap']

/-- The product of two complex Lie algebras with nondegenerate Killing
forms again has a nondegenerate Killing form. -/
theorem isKilling_complexProd [IsKilling ℂ L] [IsKilling ℂ M] :
    IsKilling ℂ (L × M) := by
  refine ⟨(LieSubmodule.toSubmodule_eq_bot _).mp ?_⟩
  change (LieIdeal.toLieSubalgebra ℂ (L × M)
    (LieIdeal.killingCompl ℂ (L × M) ⊤)).toSubmodule = ⊥
  rw [LieIdeal.coe_killingCompl_top]
  apply le_antisymm ?_ bot_le
  intro x hx
  have h (z : L × M) : killingForm ℂ (L × M) x z = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp hx) z
  have h₁ : x.1 ∈ LinearMap.ker (killingForm ℂ L) := by
    apply LinearMap.mem_ker.mpr
    ext z
    have hz := h (z, 0)
    rw [killingForm_complexProd_apply] at hz
    rw [LinearMap.zero_apply]
    simpa only [map_zero, add_zero] using hz
  have h₂ : x.2 ∈ LinearMap.ker (killingForm ℂ M) := by
    apply LinearMap.mem_ker.mpr
    ext z
    have hz := h (0, z)
    rw [killingForm_complexProd_apply] at hz
    rw [LinearMap.zero_apply]
    simpa only [map_zero, zero_add] using hz
  rw [IsKilling.ker_killingForm_eq_bot] at h₁ h₂
  rw [Submodule.mem_bot] at h₁ h₂ ⊢
  exact Prod.ext h₁ h₂

end ClassicalFPP
