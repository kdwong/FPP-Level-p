import ClassicalFPP.SectionFourTranslatedUnitaryChain

/-! The strict exponent inequalities forced by an interior centre. -/

namespace ClassicalFPP.SectionFour

/-- A pair about a centre inside a signed gap has exponent greater than one half. -/
theorem interior_paired_exponent_gt_half {γ x ℓ h : ℝ}
    (hwidth : 1 < h - ℓ) (hγl : ℓ < γ) (hγh : γ < h) (hx : 0 ≤ x)
    (hu : γ + x ≤ ℓ ∨ h ≤ γ + x) (hl : γ - x ≤ ℓ ∨ h ≤ γ - x) :
    1 / 2 < x := by
  have hu' : h ≤ γ + x := hu.resolve_left (by linarith)
  have hl' : γ - x ≤ ℓ := hl.resolve_right (by linarith)
  linarith

/-- At a positive centre at most one half, an absolute gap of width
greater than one forces the lower endpoint below the negative gap and
the exponent above one. -/
theorem small_interior_pair_negative_high {γ x ℓ h : ℝ}
    (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ) (hγl : ℓ < γ) (hγ : γ ≤ 1 / 2)
    (hx : 0 ≤ x)
    (hu : |γ + x| ≤ ℓ ∨ h ≤ |γ + x|)
    (hl : |γ - x| ≤ ℓ ∨ h ≤ |γ - x|) :
    γ - x ≤ -h ∧ 1 < x := by
  have hu' : h ≤ γ + x := by
    rw [abs_of_pos (by linarith : 0 < γ + x)] at hu
    exact hu.resolve_left (by linarith)
  have hl' : h ≤ |γ - x| := by
    apply hl.resolve_left
    intro hb
    have hb' := (abs_le.mp hb).1
    linarith
  have hn : γ - x < 0 := by
    by_contra hn
    rw [abs_of_nonneg (le_of_not_gt hn)] at hl'
    linarith
  rw [abs_of_neg hn] at hl'
  constructor <;> linarith

end ClassicalFPP.SectionFour
