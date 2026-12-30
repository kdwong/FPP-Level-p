import ClassicalFPP.SectionEightResidualPieri
import ClassicalFPP.SectionEightScalarRow

/-! The residual interval for a compact determinant character. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionEight

variable {n : ℕ} {t ε : ℤ}

/-- The compact row of the character of exponent $t/2$, in doubled
coordinates. -/
abbrev determinantSites (n : ℕ) (t : ℤ) : Sites (Fin n) :=
  Sites.ofWeight (fun _ ↦ t) (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl)

theorem determinant_longest (hn : 2 ≤ n) (ht : -1 ≤ t ∧ t ≤ 1) :
    Longest (determinantSites n t) n t := by
  exact longest_full_iff.mpr ⟨ht.1,ht.2,by omega,fun _ ↦ rfl⟩

/-- For a constant row there is no junction inequality. Both signs
are permitted at the trivial character. -/
theorem determinant_permitted (hs : ε = 1 ∨ ε = -1) (ht : ε*t ≤ 0) :
    Permitted (determinantSites n t) n t ε := by
  refine ⟨hs,ht,?_⟩
  intro i
  change t + 2 * (n : ℤ) - 2 - 4 * (i.val : ℤ) ≠ ε * (2 * (n : ℤ) + 2) + t
  rcases hs with rfl | rfl <;> omega

end ClassicalFPP.SectionEight
