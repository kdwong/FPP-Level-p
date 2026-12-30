import AlgebraicFPP.PieriCoefficient

/-! Restriction to one of the two off-diagonal corners. -/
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

def corner (s : I → Bool) (u v : I) : W →ₗ[ℂ] V :=
  if s u = true ∧ s v = false then b u v else 0

def Supported (s : I → Bool) : Prop :=
  ∀ u v, b u v ≠ 0 → s u = true ∧ s v = false

theorem corner_supported (s : I → Bool) : Supported (corner b s) s := by
  intro u v hn
  exact Classical.byContradiction fun h ↦ hn (if_neg h)

theorem Coefficient.corner {b : I → I → W →ₗ[ℂ] V} {M : EndV} {N : EndW} {i j : I}
    (h : Coefficient b M N i j) {s : I → Bool} (hs : s i = s j) :
    Coefficient (UnitaryPieri.corner b s) M N i j := by
  intro u v y
  have e := h u v y
  by_cases hu : u = i <;> by_cases hv : v = j
  · subst u v
    cases hh : s j <;> simp [UnitaryPieri.corner,hs,hh]
  · subst u
    by_cases he : s j = true ∧ s v = false <;>
      simp [UnitaryPieri.corner,hs,he,hv] at e ⊢ <;> exact e
  · subst v
    by_cases he : s u = true ∧ s j = false <;>
      simp [UnitaryPieri.corner,hs,he,hu] at e ⊢ <;> exact e
  by_cases he : s u = true ∧ s v = false <;>
    simp [UnitaryPieri.corner,he,hu,hv] at e ⊢ <;> exact e

theorem Supported.diagonal {b : I → I → W →ₗ[ℂ] V} {s : I → Bool}
    (h : Supported b s) (i : I) : b i i = 0 := by
  by_contra he
  obtain ⟨h₁,h₂⟩ := h i i he
  exact Bool.noConfusion (h₁.symm.trans h₂)

end UnitaryPieri

end ClassicalFPP
