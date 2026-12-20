import ClassicalFPP.RealSplitCentralizer

/-! Regular split centralizers after extension of real scalars. -/

noncomputable section

open Matrix
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
  {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Over every real algebra, a matrix that commutes with the specified
regular split diagonal commutes with every diagonal split direction. -/
theorem central_split_centralizer_regular_baseChange
    (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (hregular : X * Matrix.diagonal
      (fun i ↦ algebraMap ℝ R (centralRegularSplitWeights s hs i)) =
      Matrix.diagonal
        (fun i ↦ algebraMap ℝ R (centralRegularSplitWeights s hs i)) * X)
    (d : centralSplitFunctions s hs) :
    X * Matrix.diagonal
        (fun i ↦ algebraMap ℝ R (Sum.elim d.val (fun k ↦ -d.val k) i)) =
      Matrix.diagonal
        (fun i ↦ algebraMap ℝ R (Sum.elim d.val (fun k ↦ -d.val k) i)) * X := by
  ext i k
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have he := congrArg
    (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R ↦ M i k) hregular
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  by_cases hik : centralRegularSplitWeights s hs i = centralRegularSplitWeights s hs k
  · rw [centralRegularSplitWeights_equal s hs d i k hik]
    exact mul_comm _ _
  · have hu : IsUnit (algebraMap ℝ R
        (centralRegularSplitWeights s hs k - centralRegularSplitWeights s hs i)) :=
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hik))).map _
    have hz : (algebraMap ℝ R
        (centralRegularSplitWeights s hs k - centralRegularSplitWeights s hs i)) * X i k = 0 := by
      rw [map_sub]
      calc
        _ = X i k * algebraMap ℝ R (centralRegularSplitWeights s hs k) -
              algebraMap ℝ R (centralRegularSplitWeights s hs i) * X i k := by ring
        _ = 0 := sub_eq_zero.mpr he
    have hx : X i k = 0 := hu.mul_left_eq_zero.mp (by simpa only [mul_comm] using hz)
    simp only [hx, zero_mul, mul_zero]

end ClassicalFPP.SectionFour
