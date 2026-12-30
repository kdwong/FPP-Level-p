import ClassicalFPP.SectionEightRefineLevel
import ClassicalFPP.PairedGradeCount

/-! Root signs incident with the selected levels. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2800
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionFour SectionSix

variable {n d : ℕ} {t : ℤ} {S : Sites (Fin n)}
namespace Sites
variable (S : Sites (Fin n)) (a : ℝ)
local notation "c" => contentChainGrading S.signedContent

/-- No equality involving one of the distinguished levels is introduced
by the coarsening of the other levels. -/
theorem refineLevel_eq_iff {x : ℝ} (hx : |(c) x| = a) (y : ℝ) :
    S.refineLevel a x = S.refineLevel a y ↔ x = y := by
  refine ⟨fun h ↦ ?_,congrArg (S.refineLevel a)⟩
  have hy : |(c) y| = a := by
    rw [← S.refineLevel_image a y,← h,S.refineLevel_image,hx]
  simpa only [refineLevel,if_pos hx,if_pos hy] using h

theorem refineLevel_sign {x : ℝ} (hx : |(c) x| = a) (y : ℝ) :
    gradeSign (S.refineLevel a x - S.refineLevel a y) = gradeSign (x - y) := by
  have he := S.refineLevel_eq_iff a hx y
  rcases lt_trichotomy x y with h|h|h
  · have hl := (S.refineLevel_monotone a h.le).lt_of_ne (mt he.mp h.ne)
    rw [gradeSign_negative (sub_neg.mpr hl),gradeSign_negative (sub_neg.mpr h)]
  · rw [h,sub_self,sub_self]
  have hl := (S.refineLevel_monotone a h.le).lt_of_ne (Ne.symm (mt he.mp h.ne.symm))
  rw [gradeSign_positive (sub_pos.mpr hl),gradeSign_positive (sub_pos.mpr h)]

/-- Every root incident with an axis of the chosen component has the
same sign for the new grading and the original fine grading. -/
theorem component_radical (i : Fin n) (hi : |S.unitaryGrade i| = a) :
    doubleRadical (S.componentGrade a) i = doubleRadical S.signedContent i := by
  apply Finset.sum_congr rfl
  intro j _
  have hx : |(c) (S.signedContent i)| = a := hi
  have h := S.refineLevel_sign a hx (-S.signedContent j)
  rw [S.refineLevel_neg,sub_neg_eq_add,sub_neg_eq_add] at h
  exact congrArg₂ (· + ·) (S.refineLevel_sign a hx (S.signedContent j)) h

theorem component_grade_eq (i j : Fin n) (hi : |S.unitaryGrade i| = a) :
    S.componentGrade a i = S.componentGrade a j ↔ S.signedContent i = S.signedContent j :=
  S.refineLevel_eq_iff a (x := S.signedContent i) hi _

end Sites

end ClassicalFPP.SectionEight
