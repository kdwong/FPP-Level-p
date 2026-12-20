import ClassicalFPP.SectionFourCentralOrdinaryFiberCoalgebra
import ClassicalFPP.SectionFourCentralOrdinaryProjectionAdjoint

/-! Coalgebra identities for the actual complex compact fiber matrices. -/

noncomputable section

open Matrix
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "B" => ℂ ⊗[ℝ] O

theorem centralOrdinaryComplexFiberCoefficient_baseChange (q : Fin (n - s)) :
    centralOrdinaryComplexFiberCoefficient s hs q =
      (centralOrdinaryRealFiberCoefficient s hs q).map
        (Algebra.TensorProduct.includeRight : O →ₐ[ℝ] B) := by
  rw [centralOrdinaryRealFiberCoefficient_map,
    centralOrdinaryComplexFiberCoefficient_real]

/-- The actual complex defining coefficients satisfy matrix
comultiplication, over the full compact coordinate algebra. -/
theorem centralOrdinaryComplexFiberCoefficient_comul (q : Fin (n - s))
    (i j : {i : Fin n // centralSplitAxis s hs i = q}) :
    Coalgebra.comul (R := ℂ) (centralOrdinaryComplexFiberCoefficient s hs q i j) =
      ∑ l, centralOrdinaryComplexFiberCoefficient s hs q i l ⊗ₜ[ℂ]
        centralOrdinaryComplexFiberCoefficient s hs q l j := by
  let A := centralOrdinaryRealFiberCoefficient s hs q
  have hreal : Coalgebra.comul (R := ℝ) (A i j) = ∑ l, A i l ⊗ₜ[ℝ] A l j := by
    have h := congrArg (fun M : Matrix _ _ (O ⊗[ℝ] O) ↦ M i j)
      (centralOrdinaryRealFiberCoefficient_comul s hs q)
    simpa only [A, Bialgebra.comulAlgHom_apply, Matrix.map_apply, Matrix.mul_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h
  simp only [centralOrdinaryComplexFiberCoefficient_baseChange, Matrix.map_apply,
    Algebra.TensorProduct.includeRight_apply]
  change Coalgebra.comul (R := ℂ) ((1 : ℂ) ⊗ₜ[ℝ] A i j) =
    ∑ l, ((1 : ℂ) ⊗ₜ[ℝ] A i l) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℝ] A l j)
  rw [TensorProduct.comul_tmul, CommSemiring.comul_apply]
  let F : ((ℂ ⊗[ℂ] ℂ) ⊗[ℝ] (O ⊗[ℝ] O)) →ₗ[ℂ] B ⊗[ℂ] B :=
    (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℝ ℂ ℝ ℂ ℂ ℂ O O).toLinearMap
  change F (((1 : ℂ) ⊗ₜ[ℂ] 1) ⊗ₜ[ℝ] Coalgebra.comul (R := ℝ) (A i j)) = _
  rw [hreal, TensorProduct.tmul_sum, map_sum F]
  apply Finset.sum_congr rfl
  intro l _
  rfl

theorem centralOrdinaryComplexFiberCoefficient_counit (q : Fin (n - s))
    (i j : {i : Fin n // centralSplitAxis s hs i = q}) :
    Coalgebra.counit (R := ℂ) (centralOrdinaryComplexFiberCoefficient s hs q i j) =
      if i = j then 1 else 0 := by
  have hreal : Coalgebra.counit (R := ℝ)
      (centralOrdinaryRealFiberCoefficient s hs q i j) = if i = j then 1 else 0 := by
    exact congrArg (fun M : Matrix _ _ ℝ ↦ M i j)
      (centralOrdinaryRealFiberCoefficient_counit s hs q)
  rw [centralOrdinaryComplexFiberCoefficient_baseChange]
  change Coalgebra.counit (R := ℂ)
    ((1 : ℂ) ⊗ₜ[ℝ] centralOrdinaryRealFiberCoefficient s hs q i j) = _
  rw [TensorProduct.counit_tmul, hreal]
  by_cases hij : i = j <;> simp [hij]

theorem centralOrdinaryComplexFiberCoefficient_orthogonal (q : Fin (n - s)) :
    (centralOrdinaryComplexFiberCoefficient s hs q).transpose *
      centralOrdinaryComplexFiberCoefficient s hs q = 1 := by
  rw [centralOrdinaryComplexFiberCoefficient_baseChange]
  let f : O →ₐ[ℝ] B := Algebra.TensorProduct.includeRight
  have h := congrArg (fun M : Matrix _ _ O ↦ M.map f)
    (centralOrdinaryRealFiberCoefficient_orthogonal s hs q)
  simpa only [Matrix.map_mul, Matrix.transpose_map,
    Matrix.map_one _ (map_zero f) (map_one f)] using h

end ClassicalFPP.SectionFour
