import AlgebraicFPP.SpectralDecomposition

/-! Summation over a prescribed pair of rows graded by blocks. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module ℝ Y]
local notation "EndY" => Module.End ℝ Y
local notation "Mat" => Matrix I I (Module.End ℝ Y)
variable {κ : Type} [Fintype κ] [LinearOrder κ]
namespace Decomposition
variable (D : Decomposition I κ)

variable {W : Type} [AddCommMonoid W]

theorem collect (s : Bool) (f : κ → I → W) :
    (∑ i, ∑ x ∈ D.rowSet i s, f i x) =
      ∑ x, if D.row x = s then f (D.grade x) x else 0 := by
  simp only [rowSet,block,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_eq_single (D.grade x)]
  · simp
  · intro i _ hi
    simp [hi.symm]
  simp

theorem collect_pair (f : κ → κ → I → I → W) :
    (∑ i, ∑ j, ∑ x ∈ D.rowSet i false, ∑ y ∈ D.rowSet j true, f i j x y) =
      ∑ x, ∑ y, if D.row y = true ∧ D.row x = false then
        f (D.grade x) (D.grade y) x y else 0 := by
  trans ∑ i, ∑ x ∈ D.rowSet i false, ∑ j, ∑ y ∈ D.rowSet j true, f i j x y
  · exact sum_congr rfl fun i _ ↦ sum_comm
  rw [D.collect false (fun i x ↦ ∑ j, ∑ y ∈ D.rowSet j true, f i j x y)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [D.collect true (fun j y ↦ f (D.grade x) j x y)]
  by_cases h : D.row x = false <;> simp [h]

end Decomposition

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
