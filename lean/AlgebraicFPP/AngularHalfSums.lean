import SharedGK.Modules.Basic
import Mathlib.Order.Interval.Finset.Fin

/-! Half-sums of the positive roots in a pair of opposite rows. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionNine
namespace PairedSums
variable {V : Type*} [AddCommGroup V] {n : ℕ} (w : Fin n → V)

def differences : V :=
  ∑ i, ∑ j, if i < j then w i - w j else 0

def sums : V :=
  ∑ i, ∑ j, if i ≤ j then w i + w j else 0

def triangle : V := ∑ i, (n - i.val) • w i

/-- In the symplectic positive system, the two roots with first index
$i$ and second index $j > i$ add to $2e_i$. The diagonal contributes
another copy of $2e_i$. -/
theorem compact :
    differences w + sums w = triangle w + triangle w := by
  unfold differences sums triangle
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  have h (j : Fin n) :
      (if i < j then w i - w j else 0) + (if i ≤ j then w i + w j else 0) =
        if i ≤ j then w i + w i else 0 := by
    rcases lt_trichotomy i j with hij|rfl|hij
    · rw [if_pos hij,if_pos hij.le,if_pos hij.le]
      abel
    · simp
    · simp [hij.not_ge,hij.not_gt]
  simp_rw [h]
  have he : univ.filter (fun j : Fin n ↦ i ≤ j) = Ici i := by ext; simp
  rw [← sum_filter,he,sum_const,Fin.card_Ici,smul_add]

theorem all_sums :
    (∑ i, ∑ j, (w i + w j)) + ((∑ i, w i) + ∑ i, w i) = sums w + sums w := by
  let f (i j : Fin n) := if i ≤ j then w i + w j else 0
  have hd : (∑ i, w i) + ∑ i, w i =
      ∑ i, ∑ j : Fin n, if i = j then w i + w j else (0 : V) := by
    simp [sum_add_distrib]
  rw [hd]
  change _ = (∑ i, ∑ j, f i j) + ∑ i, ∑ j, f i j
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [f,h.ne,h.le,h.not_ge]
  · simp [f]
  · simp [f,h.ne.symm,h.le,h.not_ge,add_comm]

/-- The full positive system consists of two copies of the differences
and all the sums, with both orders allowed. -/
theorem full :
    (differences w + (∑ i, ∑ j, (w i + w j))) + differences w =
      ((triangle w + triangle w) - (∑ i, w i)) +
      ((triangle w + triangle w) - (∑ i, w i)) := by
  rw [← compact]
  have h := all_sums w
  rw [eq_sub_of_add_eq h]
  abel

end PairedSums
end ClassicalFPP.SectionNine
