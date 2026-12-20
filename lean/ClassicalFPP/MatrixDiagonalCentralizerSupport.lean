import ClassicalFPP.SectionFourCentralRegularSplitBaseChange

/-! Exact matrix support for the centralizer of a real diagonal element. -/

noncomputable section

open Matrix

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {I R : Type*} [Fintype I] [DecidableEq I]
  [CommRing R] [Algebra ℝ R]

/-- Over every real algebra, a matrix commutes with a real diagonal element
if and only if it has no entries between unequal real eigenspaces. -/
theorem commute_realDiagonal_iff_support (d : I → ℝ) (X : Matrix I I R) :
    Commute X (Matrix.diagonal (fun i ↦ algebraMap ℝ R (d i))) ↔
      ∀ i j, d i ≠ d j → X i j = 0 := by
  constructor
  · intro h i j hij
    have he := congrArg (fun M : Matrix I I R ↦ M i j) h.eq
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have hu : IsUnit (algebraMap ℝ R (d j - d i)) :=
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hij))).map _
    have hz : (algebraMap ℝ R (d j - d i)) * X i j = 0 := by
      rw [map_sub]
      calc
        _ = X i j * algebraMap ℝ R (d j) -
              algebraMap ℝ R (d i) * X i j := by ring
        _ = 0 := sub_eq_zero.mpr he
    exact hu.mul_left_eq_zero.mp (by simpa only [mul_comm] using hz)
  · intro h
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : d i = d j
    · rw [hij]
      exact mul_comm _ _
    · rw [h i j hij]
      simp

end ClassicalFPP.SectionFour
