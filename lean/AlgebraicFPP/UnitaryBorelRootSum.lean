import ClassicalFPP.UnitaryBlockInduction
import Mathlib.Order.Interval.Finset.Fin

/-! The sum of the positive roots in a split unitary Borel. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 560000

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- The matrix positions in the upper triangular subalgebras of
the individual split blocks. -/
abbrev splitUpper (a b : d.SplitSlot) : Prop :=
  a.1 = b.1 ∧ a.2.val ≤ b.2.val

private theorem upper_count {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, if i.val ≤ j.val then (1:ℂ) else 0) -
    (∑ j : Fin n, if j.val ≤ i.val then (1:ℂ) else 0) =
      (n:ℂ) - 1 - 2 * (i.val:ℂ) := by
  have hu : Finset.univ.filter (fun j : Fin n ↦ i.val ≤ j.val) = Finset.Ici i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, Finset.mem_Iic] <;> exact Iff.rfl
  have hl : Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val) = Finset.Iic i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, Finset.mem_Iic] <;> exact Iff.rfl
  rw [← Finset.sum_filter,← Finset.sum_filter,hu,hl,Finset.sum_const,
    Finset.sum_const,Fin.card_Ici,Fin.card_Iic]
  simp only [nsmul_eq_mul,mul_one,Nat.cast_sub i.isLt.le,Nat.cast_add,Nat.cast_one]
  ring

theorem split_upper_count (a : d.SplitSlot) :
    (∑ b, if d.splitUpper a b then (1:ℂ) else 0) -
    (∑ b, if d.splitUpper b a then (1:ℂ) else 0) = 2 * (d.splitRho a : ℂ) := by
  obtain ⟨k,i⟩ := a
  rw [Fintype.sum_sigma,Fintype.sum_sigma,← Finset.sum_sub_distrib,Finset.sum_eq_single k]
  · simp only [splitUpper,eq_self_iff_true,true_and,upper_count,splitRho]
    push_cast
    ring
  · intro l _ h
    simp [splitUpper,h,Ne.symm h]
  simp

theorem split_upper_trace (e : Fin (p+q) ≃ d.SplitSlot) (x : Fin (p+q) → ℂ) :
    (∑ i, ∑ j, if d.splitUpper (e i) (e j) then x i - x j else 0) =
      ∑ i, 2 * (d.splitRho (e i) : ℂ) * x i := by
  have h (i j) : (if d.splitUpper (e i) (e j) then x i - x j else 0) =
      (if d.splitUpper (e i) (e j) then x i else 0) -
        (if d.splitUpper (e i) (e j) then x j else 0) := by split <;> simp
  simp only [h,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ if d.splitUpper (e i) (e j) then x j else 0),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have ht := d.split_upper_count (e i)
  rw [← e.sum_comp (fun b ↦ if d.splitUpper (e i) b then (1:ℂ) else 0),
    ← e.sum_comp (fun b ↦ if d.splitUpper b (e i) then (1:ℂ) else 0)] at ht
  rw [← ht,sub_mul,Finset.sum_mul,Finset.sum_mul]
  simp only [ite_mul,one_mul,zero_mul]

end UnitaryBlockDatum

end ClassicalFPP
