import ClassicalFPP.MatrixResolutionSpectrum
import Mathlib.Data.Matrix.Basis

/-! Entrywise form of the spectral decomposition for a diagonal grading. -/
noncomputable section
open LieAlgebra Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP
namespace MatrixResolution
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I g : Type} [Fintype I] [DecidableEq I] [LieRing g] [LieAlgebra ℂ g]

/-- The resolution by individual coordinate axes. -/
def coordinateAxes (I : Type) [Fintype I] [DecidableEq I] : MatrixResolution I I where
  e i := single i i 1
  total := Matrix.sum_single_one

theorem coordinateAxes_block (X : Matrix I I ℂ) (i j : I) :
    (coordinateAxes I).block i j X = 0 ↔ X i j = 0 := by
  change single i i 1 * X * single j j 1 = 0 ↔ _
  rw [single_mul_mul_single,one_mul,mul_one]
  constructor
  · intro h
    simpa only [single_apply_same,Matrix.zero_apply] using
      congrArg (fun Y : Matrix I I ℂ ↦ Y i j) h
  intro h
  rw [h,single_zero]

theorem coordinateAxes_grading {X : Matrix I I ℂ} {r : I → ℝ}
    (h : X = diagonal fun i ↦ (r i : ℂ)) : (coordinateAxes I).Grading X r := by
  subst X
  constructor
  · intro i
    apply Matrix.ext
    intro j k
    rw [Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
    change (r j : ℂ) * single i i 1 j k = (r i : ℂ) * single i i 1 j k
    by_cases he : i = j
    · rw [he]
    rw [single_apply_of_row_ne he,mul_zero,mul_zero]
  intro i
  apply Matrix.ext
  intro j k
  rw [Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  change single i i 1 j k * (r k : ℂ) = (r i : ℂ) * single i i 1 j k
  by_cases he : i = k
  · rw [he,mul_comm]
  rw [single_apply_of_col_ne _ _ he,mul_zero,zero_mul]

theorem nonnegative_entries {L : g →ₗ⁅ℂ⁆ Matrix I I ℂ} (hi : Function.Injective L)
    {H : g} {r : I → ℝ} (hh : L H = diagonal fun i ↦ (r i : ℂ)) (X : g) :
    X ∈ nonnegativeAdjointSubalgebra H ↔ ∀ i j, r i < r j → L X i j = 0 := by
  rw [(coordinateAxes_grading hh).mem_iff hi,Upper]
  simp only [coordinateAxes_block]

end MatrixResolution

end ClassicalFPP
