import ClassicalFPP.PairedIncidentTrace

/-! The total contribution at a nonzero grade depends only on the sizes of its own absolute level and the smaller levels. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP.SectionSix

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem gradeSign_positive {x : ℝ} (hx : 0 < x) : gradeSign x = 1 := by
  simp [gradeSign,hx,hx.not_gt]

theorem gradeSign_negative {x : ℝ} (hx : x < 0) : gradeSign x = -1 := by
  simp [gradeSign,hx,hx.not_gt]

theorem grade_pair {a : ℝ} (ha : 0 < a) (b : ℝ) :
    gradeSign (a-b) + gradeSign (a+b) =
      (if |b| < a then (2 : ℂ) else 0) + (if |b| = a then 1 else 0) := by
  have hab : gradeSign (a-b) + gradeSign (a+b) =
      gradeSign (a-|b|) + gradeSign (a+|b|) := by
    rcases le_total 0 b with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,sub_neg_eq_add,← sub_eq_add_neg,add_comm]
  rw [hab,gradeSign_positive (add_pos_of_pos_of_nonneg ha (abs_nonneg b))]
  rcases lt_trichotomy |b| a with h|h|h
  · rw [gradeSign_positive (sub_pos.mpr h),if_pos h,if_neg h.ne]
    norm_num
  · simp [h,gradeSign]
  rw [gradeSign_negative (sub_neg.mpr h),if_neg h.not_gt,if_neg h.ne.symm]
  norm_num

def doubleRadical (y : I → ℝ) (i : I) : ℂ :=
  ∑ j ∈ Finset.univ.erase i, (gradeSign (y i-y j) + gradeSign (y i+y j))

def levelTrace (y : I → ℝ) (a : ℝ) : ℂ :=
  2 * ((Finset.univ.filter (fun i ↦ |y i| < a)).card : ℂ) +
    ((Finset.univ.filter (fun i ↦ |y i| = a)).card : ℂ) - 1

theorem doubleRadical_positive (y : I → ℝ) (i : I) {a : ℝ} (ha : 0 < a) (hi : y i = a) :
    doubleRadical y i = levelTrace y a := by
  unfold doubleRadical levelTrace
  have he := Finset.sum_erase_add Finset.univ (fun j ↦ gradeSign (y i-y j) + gradeSign (y i+y j))
    (Finset.mem_univ i)
  have ht : gradeSign (y i-y i) + gradeSign (y i+y i) = 1 := by
    rw [hi,grade_pair ha,abs_of_pos ha]
    simp
  rw [ht] at he
  refine (eq_sub_iff_add_eq.mpr (he.trans ?_))
  simp only [hi,grade_pair ha,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [mul_comm _ (2 : ℂ)]

theorem doubleRadical_negative (y : I → ℝ) (i : I) {a : ℝ} (ha : 0 < a) (hi : y i = -a) :
    doubleRadical y i = -levelTrace y a := by
  have he := doubleRadical_positive (-y) i ha (by simp [hi])
  have ht : levelTrace (-y) a = levelTrace y a := by simp [levelTrace]
  rw [ht] at he
  rw [← he,doubleRadical,doubleRadical,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.neg_apply,Pi.neg_apply,
    show -y i - -y j = -(y i - y j) by abel,
    show -y i + -y j = -(y i + y j) by abel,gradeSign_neg,gradeSign_neg]
  abel

end ClassicalFPP.SectionSix
