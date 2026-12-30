import AlgebraicFPP.PieriHighestWeights

/-! Only a diagonal pair of noncompact matrix entries contributes to the highest line. -/
noncomputable section
open Finset
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryPieri

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
variable {I : Type} [Fintype I] [DecidableEq I]
  (b : I → I → (W →ₗ[ℂ] V)) (g : PositiveForm V)
local notation "EndV" => Module.End ℂ V
local notation "EndW" => Module.End ℂ W

variable {b : I → I → W →ₗ[ℂ] V}
  {c : I → I → V →ₗ[ℂ] W} {φ : Module.Dual ℂ V} {x : V}

theorem coefficient_distinct (h : ∀ i : I, ∃ M : EndV, ∃ N : EndW, ∃ z : ℂ,
    Coefficient b M N i i ∧ Coefficient c N M i i ∧
      M x = z • x ∧ ∀ y, φ (M y) = z * φ y)
    (u v l m : I) (hne : u ≠ v) (hp : φ (b l m (c v u x)) ≠ 0) :
    u = l ∧ v = m := by
  have he (i : I) :
      ((if u = i then (1 : ℂ) else 0) - (if v = i then 1 else 0)) =
      ((if l = i then 1 else 0) - (if m = i then 1 else 0)) := by
    obtain ⟨M,N,z,hb,hc,hx,hφ⟩ := h i
    have e := hc.diagonal v u x
    rw [hx,map_smul] at e
    have hn := eq_sub_iff_add_eq.mpr e.symm
    have e' := hb.dual_diagonal hφ l m (c v u x)
    simp only [hn,map_sub,map_smul,smul_eq_mul,← sub_mul] at e'
    have hf := mul_right_cancel₀ hp e'
    linear_combination hf
  constructor
  · by_contra hu
    have h₁ := he u
    by_cases hm : m = u <;> norm_num [hm,hne.symm,Ne.symm hu] at h₁
  by_contra hv
  have h₂ := he v
  by_cases hl : l = v <;> norm_num [hl,hne,Ne.symm hv] at h₂

theorem coefficient_diagonal (g : PositiveForm V) (q : PositiveForm W)
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hx : x ≠ 0) (hφ : g.form x = g.form x x • φ)
    (h : ∀ i : I, ∃ M : EndV, ∃ N : EndW, ∃ z : ℂ,
      Coefficient b M N i i ∧ Coefficient (reverseAdjoint b g q) N M i i ∧
        M x = z • x ∧ ∀ y, φ (M y) = z * φ y)
    (hz : ∀ i, b i i = 0) (u v l m : I) :
    φ (b l m (g.adjoint q (b u v) x)) =
      if u = l ∧ v = m then (diagonalWeight b g q x u v : ℂ) else 0 := by
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    exact diagonalWeight_eq b g q x hx hφ _ _
  rename_i he
  by_cases e : u = v
  · subst v
    rw [hz,g.adjoint_zero,LinearMap.zero_apply,map_zero,map_zero]
  exact Classical.byContradiction fun hn ↦ he (coefficient_distinct h u v l m e hn)

end UnitaryPieri

end ClassicalFPP
