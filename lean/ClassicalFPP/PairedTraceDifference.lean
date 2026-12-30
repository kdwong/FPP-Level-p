import ClassicalFPP.PairedGradeCount
import ClassicalFPP.UnitaryBlockInduction

/-! The relative radical of an ordered union of general linear blocks. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 570000
namespace ClassicalFPP
namespace SectionSix

theorem levelTrace_sum {I : Type*} [Fintype I] (y : I → ℝ) (x : ℝ) :
    levelTrace y x = (∑ i, gradeSign (x - |y i|)) + (Fintype.card I : ℂ) - 1 := by
  have h (a : ℝ) : gradeSign (x-a) + 1 =
      (if a < x then (2 : ℂ) else 0) + if a = x then 1 else 0 := by
    rcases lt_trichotomy a x with h|h|h
    · rw [gradeSign_positive (sub_pos.mpr h),if_pos h,if_neg h.ne]
      norm_num
    · simp [h,gradeSign]
    rw [gradeSign_negative (sub_neg.mpr h),if_neg h.not_gt,if_neg h.ne.symm]
    norm_num
  have hc : (Fintype.card I : ℂ) = ∑ _ : I, (1 : ℂ) := by simp
  rw [hc,← Finset.sum_add_distrib]
  simp only [h,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
    levelTrace,mul_one]
  ring

end SectionSix

namespace UnitaryBlockDatum
open SectionSix
variable {p q : ℕ} (B : UnitaryBlockDatum p q)

theorem split_trace (hB : B.IsValid) (k : Fin B.length) :
    (∑ i : B.SplitSlot, gradeSign ((B.block k).content - (B.block i.1).content)) =
      2 * (B.rhoRadical k : ℂ) := by
  rw [Fintype.sum_sigma,rhoRadical]
  push_cast
  rw [mul_sub,mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0),
    mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hh : (B.block j).content < (B.block k).content ↔ j < k := hB.2.1.lt_iff_lt
  have hh' : (B.block k).content < (B.block j).content ↔ k < j := hB.2.1.lt_iff_lt
  simp only [gradeSign,sub_pos,sub_neg,hh,hh',Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]
  split_ifs <;> push_cast <;> ring

end UnitaryBlockDatum
end ClassicalFPP
