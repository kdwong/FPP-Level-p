import ClassicalFPP.SectionEightDeterminantSpectrum
import SharedGK.Modules.Basic

/-! The terminal example for SO*(8), with no ordinary spectral gap. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 490000
namespace ClassicalFPP.SectionEight
open SectionSix.IntegralDatum
namespace FourCoordinateExample

/-- The ordered reduced-norm exponents of the example following
Lemma 8.1 on the linear group SO*(8). -/
def x (i : Fin 2) : ℝ := if i = 0 then 7 / 2 else 3 / 2

theorem spectrum (a : ℝ) :
    a ∈ Set.range (entry x 0 0) ↔ a = 4 ∨ a = 3 ∨ a = 2 ∨ a = 1 := by
  rw [entry_range (by decide : 0 ≤ 1)]
  norm_num [Spectrum,x,Fin.exists_fin_succ] <;> tauto

/-- The four successive entries have differences one. In particular
there is no ordinary gap. -/
theorem no_gap (ℓ h : ℝ) :
    ¬ AbsoluteSpectralGap (Set.range (entry x 0 0)) ℓ h := by
  intro g
  have hh : 1 < h - ℓ := by linarith [g.width]
  have h₁ : 1 ≤ ℓ :=
    (g.separates 1 ((spectrum 1).mpr (by norm_num))).resolve_right (by linarith [g.nonneg])
  have h₂ : 2 ≤ ℓ :=
    (g.separates 2 ((spectrum 2).mpr (by norm_num))).resolve_right (by linarith)
  have h₃ : 3 ≤ ℓ :=
    (g.separates 3 ((spectrum 3).mpr (by norm_num))).resolve_right (by linarith)
  rcases (spectrum h).mp g.upper_mem with rfl | rfl | rfl | rfl <;> linarith

/-- The terminal inequality fails, and both quaternionic lines move. -/
theorem terminal_violation :
    OutsideDeterminantSpectrum x 0 0 ∧ Moving x 0 0 Set.univ := by
  have hl (i) : 1 ≤ entry x 0 0 i := by
    rcases (spectrum _).mp (Set.mem_range_self i) with h|h|h|h <;> linarith
  constructor
  · right
    intro i j _
    rw [Int.cast_zero,zero_div]
    linarith [hl i,hl j]
  apply moving_of_terminal (Or.inl rfl)
  constructor
  · intro i
    exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 1+1)
      (add_le_add (hl (.inl i)) (hl (.inr (.inl i))))
  · intro i j _
    exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 1+1)
      (add_le_add (hl (.inr (.inl i))) (hl (.inr (.inl j))))
  intro _ h
  norm_num at h

end FourCoordinateExample

end ClassicalFPP.SectionEight
