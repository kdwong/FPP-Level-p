import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneAlternatingMatrix

/-! Alternating entries on a full ordinary Levi. -/
noncomputable section
open Module Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd
variable {ι Ω g : Type} [LieRing g] [LieAlgebra ℂ g]
    {d h : ι → ℝ} {H : g}


attribute [local instance 100] LieRing.ofAssociativeRing
namespace Alternating
variable [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℂ}
    (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra D)
    (hs : Dᵀ = D) {U : Matrix ι ι ℂ} (hu : U * D = 1)

variable {m : Type} [LieRing m] [LieAlgebra ℂ m]
    (j : m →ₗ⁅ℂ⁆ g) (hi : Function.Injective j)
    (T : g) (hr : ∀ X, (∃ Y, j Y = X) ↔ ⁅T,X⁆ = 0)
    (hd : (φ T).val = Matrix.diagonal (fun i ↦ (d i:ℂ)))
    (Y : m) (hh : (φ (j Y)).val = Matrix.diagonal (fun i ↦ (h i:ℂ)))

include hi hs hu hr hd hh in
theorem chart_nonempty : Nonempty (SkewChart d h Y) := by
  exact ⟨{
  form := (form φ).comp j.toLinearMap
  inj := (injective φ hu).comp hi
  skew X := skew φ hs (j X)
  support X p q ht := by
    have h₁ := (hr _).mp ⟨X,rfl⟩
    have h₂ := action φ hd (j X) p q
    rw [h₁,map_zero,Matrix.zero_apply] at h₂
    exact (mul_eq_zero.mp h₂.symm).resolve_left (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr ht))
  onto Z hz hz' := by
    obtain ⟨X,hX⟩ := onto φ hs hu Z hz
    have hc : ⁅T,X⁆ = 0 := by
      apply injective φ hu
      ext p q
      rw [action φ hd,hX,map_zero,Matrix.zero_apply]
      by_cases he : d p + d q = 0
      · simp [he]
      rw [hz' _ _ he,mul_zero]
    obtain ⟨W,rfl⟩ := (hr _).mpr hc
    exact ⟨W,hX⟩
  action X p q := by
    change form φ (j ⁅Y,X⁆) p q = _
    rw [LieHom.map_lie]
    exact action φ hh (j X) p q
  }⟩

#print axioms chart_nonempty
end Alternating
end ClassicalFPP.SectionSeven.PlaneEnd
