import ClassicalFPP.SplitAdjointParabolic

/-! A character of the nonnegative algebra is determined by its restriction to the centralizer. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] (H : g)
local notation "Q" => nonnegativeAdjointSubalgebra H

theorem zero_on_parabolic_of_zero_on_centralizer
    (a : (Q) →ₗ[ℂ] ℂ) (ha : ∀ X Y : Q, a ⁅X,Y⁆ = 0)
    (hc : ∀ X : Q, ⁅H,X.val⁆ = 0 → a X = 0) (X : Q) : a X = 0 := by
  let W := (LinearMap.ker a).map (Q).incl.toLinearMap
  have h : (Q).toSubmodule ≤ W := by
    apply iSup_le
    intro r Y hy
    have hm : Y ∈ Q := Submodule.mem_iSup_of_mem r hy
    let Z : Q := ⟨Y,hm⟩
    refine ⟨Z,LinearMap.mem_ker.mpr ?_,rfl⟩
    have he : ⁅H,Y⁆ = (r.val:ℂ) • Y := Module.End.mem_eigenspace_iff.mp hy
    rcases eq_or_lt_of_le r.property with hz|hp
    · rw [← hz,Complex.ofReal_zero,zero_smul] at he
      exact hc Z he
    have hH : H ∈ Q := by
      change H ∈ (⨆ t : {t : ℝ // 0 ≤ t}, (ad ℂ g H).eigenspace (t.val : ℂ))
      apply Submodule.mem_iSup_of_mem ⟨0,le_rfl⟩
      exact Module.End.mem_eigenspace_iff.mpr (by
        change ⁅H,H⁆ = ((0:ℝ):ℂ) • H
        rw [lie_self,Complex.ofReal_zero,zero_smul])
    have he' : ⁅(⟨H,hH⟩ : Q),Z⁆ = (r.val:ℂ) • Z := Subtype.ext he
    have h₁ := ha ⟨H,hH⟩ Z
    rw [he',map_smul,smul_eq_mul] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (Complex.ofReal_ne_zero.mpr hp.ne')
  obtain ⟨Y,hy,he⟩ := h X.property
  exact (show Y = X from Subtype.ext he) ▸ LinearMap.mem_ker.mp hy

end ClassicalFPP
