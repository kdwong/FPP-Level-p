import ClassicalFPP.SectionEightUnitaryGrading

/-! An odd refinement of the grading on one pair of unitary levels. -/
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

/-- Opposite levels are represented by opposite numbers. -/
def levelRepresentative (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then Function.invFun c t else
    if t < 0 then -Function.invFun c (-t) else 0

theorem levelRepresentative_neg (c : ℝ → ℝ) (t : ℝ) :
    levelRepresentative c (-t) = -levelRepresentative c t := by
  rcases lt_trichotomy t 0 with h|h|h
  · simp [levelRepresentative,h,h.not_gt,neg_pos.mpr h]
  · subst t
    simp [levelRepresentative]
  · simp [levelRepresentative,h,h.not_gt,neg_lt_zero.mpr h]

variable (S : Sites (Fin n))
local notation "c" => contentChainGrading S.signedContent

theorem levelRepresentative_image (x : ℝ) :
    (c) (levelRepresentative (c) ((c) x)) = (c) x := by
  unfold levelRepresentative
  split_ifs with h h'
  · exact Function.invFun_eq ⟨x,rfl⟩
  · rw [contentChainGrading_odd,
      Function.invFun_eq (show ∃ z, (c) z = -(c) x from ⟨-x,contentChainGrading_odd _ _⟩),
      neg_neg]
  rw [contentChainGrading_zero]
  exact le_antisymm (le_of_not_gt h') (le_of_not_gt h)

/-- Retain the signed contents on one pair of levels and identify
all entries belonging to any other single level. -/
def refineLevel (a x : ℝ) : ℝ :=
  if |(c) x| = a then x else levelRepresentative (c) ((c) x)

theorem refineLevel_neg (a x : ℝ) : S.refineLevel a (-x) = -S.refineLevel a x := by
  unfold refineLevel
  rw [contentChainGrading_odd,abs_neg,levelRepresentative_neg]
  split <;> rfl

theorem refineLevel_image (a x : ℝ) : (c) (S.refineLevel a x) = (c) x := by
  unfold refineLevel
  split
  · rfl
  exact S.levelRepresentative_image _

theorem refineLevel_monotone (a : ℝ) : Monotone (S.refineLevel a) := by
  intro x y h
  rcases (contentChainGrading_monotone S.signedContent h).lt_or_eq with h'|h'
  · by_contra! hlt
    have hle := contentChainGrading_monotone S.signedContent hlt.le
    rw [S.refineLevel_image,S.refineLevel_image] at hle
    exact h'.not_ge hle
  unfold refineLevel
  rw [h']
  split
  · exact h
  exact le_rfl

def componentGrade (a : ℝ) (i : Fin n) : ℝ := S.refineLevel a (S.signedContent i)

theorem component_entry (a : ℝ) (i : Fin n ⊕ Fin n) :
    DiagonalChamber.entry (S.componentGrade a) i =
      S.refineLevel a (DiagonalChamber.entry S.signedContent i) := by
  cases i <;> simp [DiagonalChamber.entry,componentGrade,refineLevel_neg]

theorem unitary_of_component (a : ℝ) (i : Fin n ⊕ Fin n) :
    (c) (DiagonalChamber.entry (S.componentGrade a) i) =
      DiagonalChamber.entry S.unitaryGrade i := by
  rw [S.component_entry,S.refineLevel_image,S.unitary_entry]

end Sites

end ClassicalFPP.SectionEight
