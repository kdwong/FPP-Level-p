import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeBasis

/-! The two choices of nilradical of the four-dimensional exchange. -/
noncomputable section
open Module Matrix
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneExchange
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem mul_entry (i j p q : Fin 4) :
    E i j * E p q = if j = p then E i q else 0 := by
  unfold E
  split
  · subst p
    rw [single_mul_single_same,one_mul]
  next h => exact single_mul_single_of_ne _ _ _ _ h _

local macro "exchange_rel" : tactic =>
  `(tactic| (simp [Ring.lie_def, M,P,V,R,U,N,X,Q,Z,h₁,h₂,
    sub_mul,mul_sub,add_mul,mul_add,neg_mul,mul_neg,mul_entry,two_smul] <;> abel))


theorem brMQ : ⁅M,Q⁆ = 0 := by exchange_rel
theorem brMZ : ⁅M,Z⁆ = 0 := by exchange_rel
theorem brM1 : ⁅M,h₁⁆ = 0 := by exchange_rel
theorem brM2 : ⁅M,h₂⁆ = 0 := by exchange_rel

variable (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
include hσ

theorem upperP : ⁅σ • M,P - σ • V⁆ = (2:ℂ) • (P - σ • V) := by
  rcases hσ with rfl|rfl <;> simp only [one_smul,neg_smul] <;> exchange_rel

theorem upperR : ⁅σ • M,R - (-σ) • U⁆ = (2:ℂ) • (R - (-σ) • U) := by
  rcases hσ with rfl|rfl <;> simp only [neg_neg,one_smul,neg_smul] <;> exchange_rel

theorem upperN : ⁅σ • M,N - (-σ) • X⁆ = (2:ℂ) • (N - (-σ) • X) := by
  rcases hσ with rfl|rfl <;> simp only [neg_neg,one_smul,neg_smul] <;> exchange_rel

#print axioms upperN
end ClassicalFPP.SectionSeven.PlaneExchange
