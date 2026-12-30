import SharedGK.Modules.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! The parity of the prescribed sign character on the active circle. -/

noncomputable section

namespace ClassicalFPP.SectionFour

variable {n : ℕ}

/-- The negative axes of the order-two point of the active wall circle.
An end wall has one such axis and a two-line wall has two. -/
def zeroSignWallActiveAxes (p q : Fin n ⊕ Fin n) : Finset (Fin n) :=
  {Sum.elim id id p, Sum.elim id id q}

/-- The parity of the circle degrees contributing to this sign
coefficient. -/
def zeroSignWallParity (S : Finset (Fin n)) (p q : Fin n ⊕ Fin n) : ℕ :=
  (S ∩ zeroSignWallActiveAxes p q).card % 2

theorem zeroSignWallParity_lt_two (S : Finset (Fin n)) (p q : Fin n ⊕ Fin n) :
    zeroSignWallParity S p q < 2 := Nat.mod_lt _ (by decide)

/-- A circle weight of the wrong parity has a different value at the
order-two point. -/
theorem zeroSignWallParity_zpow_ne (S : Finset (Fin n)) (p q : Fin n ⊕ Fin n) (k : ℤ)
    (h : k % 2 ≠ (zeroSignWallParity S p q : ℤ)) :
    (-1 : ℂ) ^ k ≠ (-1 : ℂ) ^ zeroSignWallParity S p q := by
  have hr : zeroSignWallParity S p q = 0 ∨ zeroSignWallParity S p q = 1 := by
    have hi := zeroSignWallParity_lt_two S p q
    omega
  simp only [neg_one_zpow_eq_ite, Int.even_iff]
  rcases hr with hr | hr
  · have hn : k % 2 ≠ 0 := by simpa only [hr, Nat.cast_zero] using h
    rw [if_neg hn, hr]
    norm_num
  · have hn : k % 2 = 0 := by
      have h' : k % 2 ≠ 1 := by simpa only [hr, Nat.cast_one] using h
      omega
    rw [if_pos hn, hr]
    norm_num

end ClassicalFPP.SectionFour
