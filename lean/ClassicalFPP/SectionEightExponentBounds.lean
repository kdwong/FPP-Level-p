import SharedGK.Modules.Basic
import ClassicalFPP.SectionEightExponentTest

/-! Explicit inequalities in the reduced-norm exponents. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionEight
namespace Exponents

variable {r δ : ℕ} {x : Fin (r+1) → ℝ} {t : ℝ}

/-- With an unpaired axis the bound at the end is a single inequality.
With no unpaired axis the sum alternative is available only in the
presence of a second plane. -/
def Bounds (x : Fin (r+1) → ℝ) (δ : ℕ) (t : ℝ) : Prop :=
  (∀ i : Fin r, x i.castSucc - x i.succ ≤ 2) ∧
    if δ = 1 then x (Fin.last r) + |t| ≤ 3/2
    else x (Fin.last r) ≤ 1/2 ∨
      (0 < r ∧ x ⟨r-1,by omega⟩ + x (Fin.last r) ≤ 2)

theorem not_outside_iff : ¬Outside x δ t ↔ Bounds x δ t := by
  unfold Outside EndFailure Bounds
  rw [not_or, not_exists]
  refine and_congr (forall_congr' fun _ ↦ not_lt) ?_
  by_cases hδ : δ = 1
  · rw [if_pos hδ,if_pos hδ,not_lt]
  rw [if_neg hδ,if_neg hδ]
  simp only [not_and_or, Classical.not_imp, not_lt]

theorem no_violation_iff {u : ℤ} (hδ : δ ≤ 1) (hu : -1 ≤ u ∧ u ≤ 1)
    (hx : Antitone x) (hn : ∀ i, 0 ≤ x i) :
    ¬OutsideDeterminantSpectrum x δ u ↔ Bounds x δ ((u:ℝ)/2) :=
  (not_congr (outside_iff hδ hu hx hn)).trans not_outside_iff

end Exponents
end ClassicalFPP.SectionEight
