import ClassicalFPP.SectionFiveQuaternionicOrdinaryCartan

/-! A prescribed regular chamber refining the quaternionic ordinary split grading. -/

noncomputable section
open Langlands.RealCoveringGroups
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)

/-- Distinct positive integers on the residual and paired defining axes. -/
def quaternionicOrdinaryChamberMagnitudes : A → ℕ :=
  Sum.elim (fun j ↦ j.val + 1)
    (Sum.elim (fun i ↦ m + 2 * i.val + 1) (fun i ↦ m + 2 * i.val + 2))

theorem quaternionicOrdinaryChamberMagnitudes_positive (i : A) :
    0 < quaternionicOrdinaryChamberMagnitudes s m i := by
  rcases i with i | (i | i) <;>
    simp only [quaternionicOrdinaryChamberMagnitudes, Sum.elim_inl, Sum.elim_inr] <;> omega

theorem quaternionicOrdinaryChamberMagnitudes_injective :
    Function.Injective (quaternionicOrdinaryChamberMagnitudes s m) := by
  rintro (i | (i | i)) (j | (j | j)) h
  all_goals simp only [quaternionicOrdinaryChamberMagnitudes, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · have hi := i.isLt; omega
  · have hi := i.isLt; omega
  · have hj := j.isLt; omega
  · exact congrArg (fun i : Fin s ↦ (Sum.inr (Sum.inl i) : A)) (Fin.ext (by omega))
  · omega
  · have hj := j.isLt; omega
  · omega
  · exact congrArg (fun i : Fin s ↦ (Sum.inr (Sum.inr i) : A)) (Fin.ext (by omega))

/-- Negative residual coordinates and successively increasing positive
paired coordinates, with the second coordinate larger within each line. -/
def quaternionicOrdinaryChamberCoordinates : A → ℝ :=
  Sum.elim (fun j ↦ -(quaternionicOrdinaryChamberMagnitudes s m (.inl j) : ℝ))
    (fun i ↦ (quaternionicOrdinaryChamberMagnitudes s m (.inr i) : ℝ))

private theorem chamber_abs (i : A) :
    |quaternionicOrdinaryChamberCoordinates s m i| =
      (quaternionicOrdinaryChamberMagnitudes s m i : ℝ) := by
  cases i <;> simp [quaternionicOrdinaryChamberCoordinates]

private theorem chamber_nonzero (i : A) :
    quaternionicOrdinaryChamberCoordinates s m i ≠ 0 := by
  apply abs_ne_zero.mp
  rw [chamber_abs]
  exact_mod_cast (ne_of_gt (quaternionicOrdinaryChamberMagnitudes_positive s m i))

private theorem chamber_abs_injective :
    Function.Injective (fun i : A ↦ |quaternionicOrdinaryChamberCoordinates s m i|) := by
  intro i j h
  dsimp only at h
  rw [chamber_abs, chamber_abs] at h
  apply quaternionicOrdinaryChamberMagnitudes_injective s m
  exact_mod_cast h

/-- All signed defining coordinates are distinct, in every rank. -/
theorem quaternionicOrdinaryChamberCoordinates_signed_injective :
    Function.Injective (OrdinaryInduction.splitDiagonalWeights (R := ℝ)
      (quaternionicOrdinaryChamberCoordinates s m)) := by
  rintro (i | i) (j | j) h
  all_goals simp only [OrdinaryInduction.splitDiagonalWeights, Sum.elim_inl, Sum.elim_inr,
    Algebra.algebraMap_self_apply] at h
  · exact congrArg Sum.inl (chamber_abs_injective s m (congrArg abs h))
  · have hij : i = j := chamber_abs_injective s m (by simpa using congrArg abs h)
    subst j
    exfalso
    exact chamber_nonzero s m i (by linarith)
  · have hij : i = j := chamber_abs_injective s m (by simpa using congrArg abs h)
    subst j
    exfalso
    exact chamber_nonzero s m i (by linarith)
  · exact congrArg Sum.inr (chamber_abs_injective s m (by simpa using congrArg abs h))

/-- The specified full positive Cartan of the original quaternionic group.
Its regularity is proved, rather than assumed as an additional datum. -/
def quaternionicResidualOrdinaryPositiveCartan :=
  quaternionicOrdinaryPositiveCartan s m (quaternionicOrdinaryChamberCoordinates s m)
    (quaternionicOrdinaryChamberCoordinates_signed_injective s m)

end ClassicalFPP.SectionFive
