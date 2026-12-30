import Mathlib.Algebra.BigOperators.Ring.Finset
import ClassicalFPP.SectionEightSigns

/-! The root sum at a possibly singular site and the signed contents. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
namespace Sites
variable {ι : Type*} [Fintype ι] (S : Sites ι)

/-- The sign is zero on the wall. -/
def polarity (a : ℤ) : ℝ := if 0 < a then 1 else if a < 0 then -1 else 0

theorem polarity_neg (a : ℤ) : polarity (-a) = -polarity a := by
  unfold polarity
  split_ifs <;> first | omega | norm_num

/-- The contribution of the two roots involving a second index. -/
theorem contribution (i j : ι) :
    polarity (S.val i - S.val j) + (if i = j then 0 else polarity (S.val i + S.val j)) =
    S.orientation i * ((if S.radius j < S.radius i then 1 else 0) +
      (if S.radius j ≤ S.radius i then 1 else 0) - (if i = j then 1 else 0)) := by
  by_cases hij : i = j
  · subst j
    simp [polarity]
  have hn : S.val i ≠ S.val j := S.injective.ne hij
  rw [if_neg hij,if_neg hij]
  unfold polarity orientation
  have hm (k : ι) : S.radius k = max (S.val k) (-S.val k) := abs_eq_max_neg
  have hi := hm i
  have hj := hm j
  split_ifs <;> first | omega | norm_num

theorem signed_root_sum (i : ι) :
    S.signedContent i = (S.val i : ℝ) / 2 - (1/2 : ℝ) *
      ∑ j, (polarity (S.val i - S.val j) + if i = j then 0 else polarity (S.val i + S.val j)) := by
  have he : S.orientation i * (S.radius i : ℝ) = (S.val i : ℝ) := by
    rw [← S.orientation_mul]
    rcases S.orientation_sign i with h|h <;> rw [h] <;> ring
  simp_rw [S.contribution i]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hl : (∑ j, if S.radius j < S.radius i then (1 : ℝ) else 0) = (S.below i).card := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  have hu : (∑ j, if S.radius j ≤ S.radius i then (1 : ℝ) else 0) = (S.through i).card := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [hl,hu,signedContent,content,twiceContent]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,Int.cast_add,Int.cast_one,
    Int.cast_sub,Int.cast_natCast]
  linarith only [he]

theorem signed_mono {i j : ι} (h : S.val i ≤ S.val j) :
    S.signedContent i ≤ S.signedContent j := by
  simp only [signedContent,orientation]
  split_ifs with hi hj
  · simp only [one_mul]
    exact S.content_mono (by simp only [radius,abs_eq_max_neg]; omega)
  · omega
  · simp only [neg_one_mul,one_mul]
    linarith [S.nonnegative i,S.nonnegative j]
  simp only [neg_one_mul,neg_le_neg_iff]
  exact S.content_mono (by simp only [radius,abs_eq_max_neg]; omega)

theorem signed_sum_nonneg {i j : ι} (h : 0 ≤ S.val i + S.val j) :
    0 ≤ S.signedContent i + S.signedContent j := by
  simp only [signedContent,orientation]
  split_ifs with hi hj
  · simp only [one_mul]
    exact add_nonneg (S.nonnegative i) (S.nonnegative j)
  · simp only [one_mul,neg_one_mul]
    linarith [S.content_mono (show S.radius j ≤ S.radius i by simp only [radius,abs_eq_max_neg]; omega)]
  · simp only [one_mul,neg_one_mul]
    linarith [S.content_mono (show S.radius i ≤ S.radius j by simp only [radius,abs_eq_max_neg]; omega)]
  omega

theorem signed_sum_nonpos {i j : ι} (h : S.val i + S.val j ≤ 0) :
    S.signedContent i + S.signedContent j ≤ 0 := by
  simp only [signedContent,orientation]
  split_ifs with hi hj
  · have hi' : S.content i = 0 := (S.content_zero_iff i).mpr (by omega)
    have hj' : S.content j = 0 := (S.content_zero_iff j).mpr (by omega)
    simp [hi',hj']
  · simp only [one_mul,neg_one_mul]
    linarith [S.content_mono (show S.radius i ≤ S.radius j by simp only [radius,abs_eq_max_neg]; omega)]
  · simp only [one_mul,neg_one_mul]
    linarith [S.content_mono (show S.radius j ≤ S.radius i by simp only [radius,abs_eq_max_neg]; omega)]
  simp only [neg_one_mul]
  linarith [S.nonnegative i,S.nonnegative j]

end Sites
end ClassicalFPP.SectionEight
