import ClassicalFPP.SectionEightUnitaryGrading
import ClassicalFPP.SectionFourLocalShiftedSites

/-! The positive and negative rows of a nonzero component of the folded contents. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 670000
namespace ClassicalFPP.SectionEight
open SectionFour
variable {n : ℕ} (S : Sites (Fin n)) (a : ℝ)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "top₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "bot₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a

namespace Sites

theorem grade_sign (i : Fin n) :
    (0 < S.unitaryGrade i ↔ 0 < S.val i) ∧
    (S.unitaryGrade i < 0 ↔ S.val i < 0) := by
  have hp : 0 < S.unitaryGrade i ↔ 0 < S.signedContent i :=
    contentChainGrading_pos_iff _ _
  have hz := S.unitaryGrade_ne_zero i
  rcases lt_trichotomy (S.val i) 0 with h|h|h
  · have hc := lt_of_le_of_ne (S.nonnegative i) (Ne.symm (mt (S.content_zero_iff i).mp h.ne))
    have hs : S.signedContent i < 0 := by
      simp [signedContent,orientation,not_le.mpr h,hc]
    exact ⟨iff_of_false (mt hp.mp hs.not_gt) h.not_gt,
      iff_of_true (lt_of_le_of_ne (le_of_not_gt (mt hp.mp hs.not_gt)) (hz.mpr hs.ne)) h⟩
  · have hs : S.signedContent i = 0 := by simp [signedContent,(S.content_zero_iff i).mpr h]
    have hg : S.unitaryGrade i = 0 := not_ne_iff.mp (mt hz.mp (not_not.mpr hs))
    simp [h,hg]
  have hc := lt_of_le_of_ne (S.nonnegative i) (Ne.symm (mt (S.content_zero_iff i).mp h.ne'))
  have hg := hp.mpr (by simp [signedContent,orientation,h.le,hc])
  exact ⟨iff_of_true hg h,iff_of_false hg.not_gt h.not_gt⟩

theorem grade_abs (i : Fin n) :
    |S.unitaryGrade i| = contentChainGrading S.signedContent (S.content i) := by
  rw [← S.abs_signed i]
  unfold unitaryGrade
  rcases le_total 0 (S.signedContent i) with h|h
  · have hg := contentChainGrading_monotone S.signedContent h
    rw [contentChainGrading_zero] at hg
    rw [abs_of_nonneg h,abs_of_nonneg hg]
  have hg := contentChainGrading_monotone S.signedContent h
  rw [contentChainGrading_zero] at hg
  rw [abs_of_nonpos h,abs_of_nonpos hg,contentChainGrading_odd]

theorem grade_close {i j : Fin n} (hi : S.val i ≠ 0) (hj : S.val j ≠ 0)
    (hij : |S.content i - S.content j| ≤ 1) :
    |S.unitaryGrade i| = |S.unitaryGrade j| := by
  rw [S.grade_abs,S.grade_abs]
  let A := positiveContentValues S.signedContent
  have hA : ∀ x ∈ A, 0 < x := fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hm (k : Fin n) (hk : S.val k ≠ 0) : S.content k ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k,Finset.mem_univ _,S.abs_signed k⟩,
      lt_of_le_of_ne (S.nonnegative k) (Ne.symm (mt (S.content_zero_iff k).mp hk))⟩
  rcases le_total (S.content i) (S.content j) with h|h
  · exact contentChainStep_eq_of_close A hA (hm i hi) h (by linarith [(abs_le.mp hij).1])
  exact (contentChainStep_eq_of_close A hA (hm j hj) h (abs_le.mp hij).2).symm

theorem top_level (i : Fin n) : i ∈ Set.range (top₀) ↔ S.unitaryGrade i = a := by
  rw [contentLevelIndex, Finset.range_orderEmbOfFin]
  simp [contentLevelIndexSet]

theorem bottom_level (i : Fin n) : i ∈ Set.range (bot₀) ↔ S.unitaryGrade i = -a := by
  constructor
  · rintro ⟨j,rfl⟩
    exact contentNegativeLevelIndex_level _ _ _
  intro hi
  obtain ⟨j,rfl⟩ := (S.top_level (-a) i).mpr hi
  exact ⟨j.rev,by simp [contentNegativeLevelIndex]⟩

end Sites

end ClassicalFPP.SectionEight
