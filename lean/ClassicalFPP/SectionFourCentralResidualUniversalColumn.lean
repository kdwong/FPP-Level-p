import ClassicalFPP.SectionFourCentralResidualNativeCompact
import ClassicalFPP.SectionFourUniversalCompactBlock

/-! The original universal compact defining coordinates on every
unpaired axis of the actual ordinary Levi. -/

noncomputable section
open Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Idx" => Fin n ⊕ Fin n

/-- The full universal compact matrix is recovered from its actual
fibre matrices, before taking any points or connected components. -/
theorem centralOrdinaryUniversal_matrix_eq_fiberAssembly :
    centralOriginalOrdinaryComplexGenericMatrix s hs =
      centralOrdinaryCompactFiberOriginalMatrix s hs
        (centralOrdinaryComplexFiberCoefficient s hs) := by
  let A : Matrix (Fin n) (Fin n) B :=
    centralOrdinaryCompactFiberAssembly s hs (centralOrdinaryComplexFiberCoefficient s hs)
  let C : Matrix Idx Idx B := (centralRealCartanChange s hs).val.map (algebraMap ℝ B)
  let Ci : Matrix Idx Idx B := ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ B)
  let M : Matrix Idx Idx B := centralOriginalOrdinaryComplexGenericMatrix s hs
  have hc (X : Matrix Idx Idx ℝ) :
      (X.map (algebraMap ℝ ℂ)).map (algebraMap ℂ B) = X.map (algebraMap ℝ B) := by
    ext i j
    exact IsScalarTower.algebraMap_apply ℝ ℂ B (X i j)
  have ha : Ci * M * C = Matrix.fromBlocks A 0 0 A := by
    have h := centralOrdinaryComplexFiberCoefficient_assembly s hs
    dsimp only at h
    rw [hc, hc] at h
    exact h
  have hCCi : C * Ci = 1 := by
    have h := congrArg (fun Z : Matrix.symplecticGroup (Fin n) ℝ ↦
      Z.val.map (algebraMap ℝ B)) (mul_inv_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one, Matrix.map_mul,
      Matrix.map_one _ (map_zero _) (map_one _)] using h
  calc
    M = (C * Ci) * M * (C * Ci) := by rw [hCCi, Matrix.one_mul, Matrix.mul_one]
    _ = C * (Ci * M * C) * Ci := by simp only [Matrix.mul_assoc]
    _ = C * Matrix.fromBlocks A 0 0 A * Ci := by rw [ha]
    _ = _ := rfl

/-- Every original native compact coordinate column on an unpaired
axis is exactly its coordinate sign, over the full coefficient algebra. -/
theorem centralOrdinaryUniversal_native_residual_column
    (i j : Fin n) (hi : s ≤ i.val ∧ i.val < n - s) :
    (((compactUniversalCayleyMatrix n).toBlocks₂₂).map
      (centralOriginalOrdinaryComplexRestriction s hs)) j i =
      if j = i then centralOrdinaryCompactFiberAssembly s hs
        (centralOrdinaryComplexFiberCoefficient s hs) i i else 0 := by
  have hn : (scalarSymplecticCayley (centralOriginalOrdinaryComplexGenericMatrix s hs)).toBlocks₂₂ =
      ((compactUniversalCayleyMatrix n).toBlocks₂₂).map
        (centralOriginalOrdinaryComplexRestriction s hs) := by
    rw [centralOriginalOrdinaryComplexGenericMatrix_restriction]
    have h := scalarSymplecticCayley_map
      (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom (compactComplexDefiningMatrix n)
    exact (congrArg (fun X : Matrix Idx Idx B ↦ X.toBlocks₂₂) h).symm
  rw [← hn, centralOrdinaryUniversal_matrix_eq_fiberAssembly s hs]
  exact centralFiberNative_residual_column s hs
    (centralOrdinaryComplexFiberCoefficient s hs) i j hi

end ClassicalFPP.SectionFour
