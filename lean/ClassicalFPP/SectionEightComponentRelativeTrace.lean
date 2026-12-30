import ClassicalFPP.SectionEightUnitaryTrace
import ClassicalFPP.SectionEightComponentLabels
import ClassicalFPP.PairedTraceDifference

/-! Cancellation of contributions from all other components in the relative half-sum. -/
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
open SectionSix
namespace Sites
variable (ha : 0 < a)
local notation "idx" => Sites.componentIndex S a
local notation "I₀" => Fin p₀ ⊕ Fin q₀

theorem component_grade_mono {i j : Fin n} (h : S.content i ≤ S.content j) :
    |S.unitaryGrade i| ≤ |S.unitaryGrade j| := by
  rw [S.grade_abs,S.grade_abs]
  exact contentChainGrading_monotone _ h

include ha in
theorem component_trace_difference (k : Fin n) (hk : |S.unitaryGrade k| = a) :
    levelTrace S.signedContent (S.content k) - S.componentTrace a ha =
      ∑ i : I₀, gradeSign (S.content k - S.content ((idx) i)) := by
  rw [← S.level_trace a ha,levelTrace_sum,levelTrace_sum,sub_sub_sub_cancel_right,
    add_sub_add_right_eq_sub,← Finset.sum_sub_distrib]
  have he : Finset.univ.image (idx) = Finset.univ.filter fun i ↦ |S.unitaryGrade i| = a := by
    ext i
    simp [← S.componentIndex_range a ha,Set.mem_range]
  have hsum : (∑ i ∈ Finset.univ.image (idx), gradeSign (S.content k - S.content i)) =
      ∑ i : I₀, gradeSign (S.content k - S.content ((idx) i)) :=
    Finset.sum_image (S.componentIndex_injective a ha).injOn
  rw [← hsum,he,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [S.abs_signed]
  rcases lt_trichotomy |S.unitaryGrade i| a with h|h|h
  · have ht : S.content i < S.content k :=
      lt_of_not_ge fun e ↦ h.not_ge (hk.symm.trans_le (S.component_grade_mono e))
    rw [gradeSign_positive (sub_pos.mpr ht),gradeSign_positive (sub_pos.mpr h),if_neg h.ne,
      sub_self]
  · simp [h,gradeSign]
  have ht : S.content k < S.content i :=
    lt_of_not_ge fun e ↦ h.not_ge ((S.component_grade_mono e).trans_eq hk)
  rw [gradeSign_negative (sub_neg.mpr ht),gradeSign_negative (sub_neg.mpr h),
    if_neg h.ne.symm,sub_self]

include ha in
theorem relative_trace (B : UnitaryBlockDatum p₀ q₀) (hB : B.IsValid)
    (e : B.SplitSlot ≃ I₀) (s : ℝ)
    (he : ∀ j, S.content ((idx) (e j)) = (B.block j.1).content - s)
    (j : B.SplitSlot) :
    levelTrace S.signedContent (S.content ((idx) (e j))) - S.componentTrace a ha =
      2 * (B.rhoRadical j.1 : ℂ) := by
  have hx := (S.componentIndex_range a ha _).mp ⟨e j,rfl⟩
  rw [S.component_trace_difference a ha _ hx,← B.split_trace hB,
    ← Equiv.sum_comp e (fun i ↦ gradeSign (S.content ((idx) (e j)) - S.content ((idx) i)))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [he,he,sub_sub_sub_cancel_right]

end Sites

end ClassicalFPP.SectionEight
