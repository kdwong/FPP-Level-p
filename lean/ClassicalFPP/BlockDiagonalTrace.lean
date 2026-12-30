import SharedGK.Modules.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! The diagonal differences in an upper block triangular algebra. -/
noncomputable section
open scoped Classical
open Finset
set_option autoImplicit false
set_option maxHeartbeats 460000
namespace ClassicalFPP

private theorem sum_diagonal_differences {J : Type*} [Fintype J]
    (r : J → J → Prop) [DecidableRel r] (a : J → ℂ) :
    (∑ i, ∑ j, if r i j then a i - a j else 0) =
      ∑ i, ((∑ j, if r i j then a i else 0) - (∑ j, if r j i then a i else 0)) := by
  have h (i j : J) : (if r i j then a i - a j else 0) =
      (if r i j then a i else 0) - (if r i j then a j else 0) := by split <;> simp
  simp only [h,Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm

variable {n : ℕ} {T : Type*} [Fintype T]
local notation "I" => Fin (n+1)

private theorem sum_diagonal_entry (i : I) (z : ℂ) :
    (∑ j : I × T, if i ≤ j.1 then z else 0) -
      (∑ j : I × T, if j.1 ≤ i then z else 0) =
        (Fintype.card T : ℂ) * (n - 2 * (i.val : ℂ)) * z := by
  have hg : univ.filter (fun j : I ↦ i ≤ j) = Ici i := by ext; simp
  have hl : univ.filter (fun j : I ↦ j ≤ i) = Iic i := by ext; simp
  have hle : i.val ≤ n+1 := i.isLt.le
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  change (∑ j : I, ∑ _ : T, if i ≤ j then z else 0) -
    (∑ j : I, ∑ _ : T, if j ≤ i then z else 0) = _
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  simp only [← Finset.sum_filter,hg,hl,Finset.sum_const,nsmul_eq_mul,Fin.card_Ici,Fin.card_Iic,
    Nat.cast_sub hle,Nat.cast_add,Nat.cast_one]
  ring

/-- On a matrix with square diagonal blocks, the coefficient of each
block trace is the block size times the number of later blocks minus
the block size times the number of earlier blocks. -/
theorem sum_block_diagonal_differences (a : I × T → ℂ) :
    (∑ i, ∑ j, if i.1 ≤ j.1 then a i - a j else 0) =
      ∑ i : I, (Fintype.card T : ℂ) * (n - 2 * (i.val : ℂ)) * ∑ t : T, a (i,t) := by
  rw [sum_diagonal_differences (fun i j : I × T ↦ i.1 ≤ j.1),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ sum_diagonal_entry (T := T) i (a (i,t))

end ClassicalFPP
