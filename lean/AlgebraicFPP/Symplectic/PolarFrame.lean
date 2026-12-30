import SharedGK.Modules.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Perm.Basic

/-! Matched axes and a regular element in the off-diagonal subspace. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PolarRestriction

variable {I : Type*} {s : I → Bool}

/-- A partial matching of the two rows. An unmatched index is fixed
by the permutation and has coefficient zero. The square of a nonzero
coefficient distinguishes its pair from every other pair. -/
structure Frame (s : I → Bool) where
  mate : Equiv.Perm I
  involutive : Function.Involutive mate
  cross : ∀ i, mate i ≠ i → s (mate i) ≠ s i
  coeff : I → ℂ
  neg : ∀ i, coeff (mate i) = -coeff i
  active : ∀ i, coeff i = 0 ↔ mate i = i
  regular : ∀ i j, s i ≠ s j → j ≠ mate i → coeff j ^ 2 ≠ coeff i ^ 2

namespace Frame
variable (D : Frame s)

@[simp] theorem twice (i : I) : D.mate (D.mate i) = i := D.involutive i

theorem coeff_ne (i : I) (hi : D.mate i ≠ i) : D.coeff i ≠ 0 :=
  fun h ↦ hi ((D.active i).mp h)

theorem other (i j : I) (h : s i ≠ s j) (hi : D.mate i ≠ i) :
    s (D.mate i) = s j := by
  have he := D.cross i hi
  revert he h
  generalize s (D.mate i) = a
  generalize s i = b
  generalize s j = c
  cases a <;> cases b <;> cases c <;> decide

end Frame
end ClassicalFPP.PolarRestriction
