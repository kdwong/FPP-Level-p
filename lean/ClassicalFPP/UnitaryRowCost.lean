import ClassicalFPP.UnitaryBlockData
import SharedGK.Modules.Basic

/-! The central weight and shifted norm of the two compact rows. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.UnitaryWeight

variable {p q : ℕ} (v w : UnitaryWeight p q)

/-- The central diagonal weight of the two compact rows. -/
def rowTotal : ℝ := ∑ i, v.top i + ∑ j, v.bottom j

def entries : Fin p ⊕ Fin q → ℝ := Sum.elim v.top v.bottom

/-- The coordinates after addition of twice the compact half sum. -/
def shiftedEntries : Fin p ⊕ Fin q → ℝ :=
  Sum.elim (fun i ↦ v.top i + (p : ℝ) - 1 - 2 * (i : ℕ))
    (fun j ↦ v.bottom j + (q : ℝ) - 1 - 2 * (j : ℕ))

theorem entries_cost : v.cost = ∑ i, v.shiftedEntries i ^ 2 := by
  rw [Fintype.sum_sum_type]
  rfl

theorem shifted_sub (i : Fin p ⊕ Fin q) :
    w.shiftedEntries i - v.shiftedEntries i = w.entries i - v.entries i := by
  cases i <;> simp [shiftedEntries,entries]

theorem shifted_sum (h : w.rowTotal = v.rowTotal) :
    ∑ i, (w.shiftedEntries i - v.shiftedEntries i) = 0 := by
  simp only [shifted_sub,Finset.sum_sub_distrib,Fintype.sum_sum_type]
  exact sub_eq_zero.mpr h

end ClassicalFPP.UnitaryWeight
