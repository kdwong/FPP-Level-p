import ClassicalFPP.MatrixDiagonalCentralizerSupport
import ClassicalFPP.SectionFourCentralOrdinaryCompactSplitFixed

/-! Full compact ordinary-Levi matrices preserve the individual regular
split eigenspaces, including over the entire coordinate algebra. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Idx" => Fin n ⊕ Fin n

/-- In the real mixed Cartan frame, every entry between distinct regular
split eigenspaces of the full compact ordinary Levi vanishes. -/
theorem centralOriginalOrdinaryCompact_generic_block_support
    (i j : Idx)
    (hij : centralRegularSplitWeights s hs i ≠
      centralRegularSplitWeights s hs j) :
    let C : Matrix Idx Idx O :=
      (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
    let Cinv : Matrix Idx Idx O :=
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
    (Cinv * centralOriginalOrdinaryGenericMatrix s hs * C) i j = 0 := by
  let C : Matrix Idx Idx O :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
  let Cinv : Matrix Idx Idx O :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
  let D : Matrix Idx Idx O :=
    Matrix.diagonal (fun k ↦ algebraMap ℝ O (centralRegularSplitWeights s hs k))
  have hleft : C * Cinv = 1 := by
    change (centralRealCartanChange s hs).val.map (algebraMap ℝ O) *
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O) = 1
    rw [← Matrix.map_mul]
    have he := congrArg (fun X : Matrix.symplecticGroup (Fin n) ℝ ↦
      X.val.map (algebraMap ℝ O))
        (mul_inv_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one,
      Matrix.map_one (algebraMap ℝ O) (map_zero _) (map_one _)] using he
  have hright : Cinv * C = 1 := by
    change ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O) *
      (centralRealCartanChange s hs).val.map (algebraMap ℝ O) = 1
    rw [← Matrix.map_mul]
    have he := congrArg (fun X : Matrix.symplecticGroup (Fin n) ℝ ↦
      X.val.map (algebraMap ℝ O))
        (inv_mul_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one,
      Matrix.map_one (algebraMap ℝ O) (map_zero _) (map_one _)] using he
  have hframe : C * D * Cinv =
      (centralRegularRealSplit s hs).val.map (algebraMap ℝ O) := by
    have h := congrArg
      (fun M : Matrix Idx Idx ℝ ↦ M.map (algebraMap ℝ O))
      (centralRealCartanChange_split s hs
        (centralRegularSplitFunction s hs).val
        (centralRegularSplitFunction s hs).property)
    rw [Matrix.map_mul, Matrix.map_mul] at h
    change C * (RealMixedCartan.splitDiagonal
        (Matrix.diagonal (centralRegularSplitFunction s hs).val)).map
        (algebraMap ℝ O) * Cinv =
      (centralRegularRealSplit s hs).val.map (algebraMap ℝ O) at h
    have hdiag : D = (RealMixedCartan.splitDiagonal
        (Matrix.diagonal (centralRegularSplitFunction s hs).val)).map
          (algebraMap ℝ O) := by
      ext a b
      rcases a with a | a <;> rcases b with b | b <;>
        (by_cases hab : a = b <;>
          simp [D, centralRegularSplitWeights, centralRegularSplitFunction,
            RealMixedCartan.splitDiagonal, Matrix.fromBlocks, hab])
    rw [hdiag]
    exact h
  have hcomm : Commute (centralOriginalOrdinaryGenericMatrix s hs) (C * D * Cinv) := by
    rw [hframe]
    exact centralOriginalOrdinaryGenericMatrix_commute_split s hs
  have hconj : Commute (Cinv * centralOriginalOrdinaryGenericMatrix s hs * C) D := by
    change Cinv * centralOriginalOrdinaryGenericMatrix s hs * C * D =
      D * (Cinv * centralOriginalOrdinaryGenericMatrix s hs * C)
    calc
      Cinv * centralOriginalOrdinaryGenericMatrix s hs * C * D =
          Cinv * (centralOriginalOrdinaryGenericMatrix s hs * (C * D * Cinv)) * C := by
            simp only [Matrix.mul_assoc, hright, Matrix.mul_one]
      _ = Cinv * ((C * D * Cinv) * centralOriginalOrdinaryGenericMatrix s hs) * C := by
        rw [hcomm.eq]
      _ = D * (Cinv * centralOriginalOrdinaryGenericMatrix s hs * C) := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Cinv C, hright, Matrix.one_mul]
  exact (commute_realDiagonal_iff_support
    (fun k ↦ centralRegularSplitWeights s hs k)
    (Cinv * centralOriginalOrdinaryGenericMatrix s hs * C)).mp hconj i j hij

end ClassicalFPP.SectionFour
