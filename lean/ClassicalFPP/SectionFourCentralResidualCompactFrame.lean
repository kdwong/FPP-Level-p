import ClassicalFPP.SectionFourCentralResidualCompactMatrix
import ClassicalFPP.MixedCartanCoordinates

/-! Residual sign matrices retain their diagonal form in the actual
real and complex common-Cartan frames. -/

noncomputable section
open Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

section Matrices

variable {n : ℕ}

/-- A repeated block commuting with B commutes with the real mixed
change of frame determined by B. -/
theorem repeatBlock_commute_realMixedChange
    (B : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℂ)
    (hBD : B.map (algebraMap ℝ ℂ) * D = D * B.map (algebraMap ℝ ℂ)) :
    (RealMixedCartan.change B).map (algebraMap ℝ ℂ) * Matrix.fromBlocks D 0 0 D =
      Matrix.fromBlocks D 0 0 D * (RealMixedCartan.change B).map (algebraMap ℝ ℂ) := by
  have hc : (RealMixedCartan.change B).map (algebraMap ℝ ℂ) =
      (RealMixedCartan.coefficient : ℂ) • Matrix.fromBlocks 1
        (-(B.map (algebraMap ℝ ℂ))) (B.map (algebraMap ℝ ℂ)) 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> by_cases hij : i = j <;>
      simp [RealMixedCartan.change, Matrix.fromBlocks, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply, hij]
  rw [hc, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul, Matrix.mul_neg, neg_zero, hBD]

/-- The same repeated block commutes with the complex phase change. -/
theorem repeatBlock_commute_phaseChange
    (B D : Matrix (Fin n) (Fin n) ℂ) (hBD : B * D = D * B) :
    MixedCartanDiagonalization.change B * Matrix.fromBlocks D 0 0 D =
      Matrix.fromBlocks D 0 0 D * MixedCartanDiagonalization.change B := by
  simp only [MixedCartanDiagonalization.change, MixedCartanDiagonalization.phase,
    MixedCartanDiagonalization.phaseInverse, Matrix.fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_zero, sub_zero, sub_self, hBD]

end Matrices

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "K" => centralOrdinaryCompactFiberGroups s hs ℂ
local notation "P" => centralPairedMatrix s hs
local notation "p" => centralOrdinaryCompactComplexFiberPoint s hs
local notation "M" => centralOriginalOrdinaryComplexGenericMatrix s hs

/-- The residual diagonal commutes with the actual paired-axis matrix. -/
theorem centralResidualCompact_diagonal_commute
    (F : K) (hF : ∀ q : Fin (n - s), q.val < s → (F q).val = 1) :
    (P).map (algebraMap ℝ ℂ) *
        Matrix.diagonal (centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).val)).diag =
      Matrix.diagonal (centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).val)).diag *
        (P).map (algebraMap ℝ ℂ) := by
  let A := centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).val)
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have he : ((P).map (algebraMap ℝ ℂ)) i j =
      if centralPairedAxes s hs i = j then 1 else 0 := by
    by_cases hij : centralPairedAxes s hs i = j <;> simp [centralPairedMatrix_entry, hij]
  rw [he]
  by_cases hij : centralPairedAxes s hs i = j
  · have hd : A.diag j = A.diag i := by
      rw [← hij]
      exact centralFiberAssembly_diagonal_paired s hs _ hF i
    simp only [if_pos hij, one_mul, mul_one]
    exact hd
  · simp [hij]

/-- The original full compact matrix is the repeated residual diagonal,
including every possible sign component. -/
theorem centralResidualCompact_point_matrix
    (F : K) (hF : ∀ q : Fin (n - s), q.val < s → (F q).val = 1) :
    (M).map ((p) F) =
      let A := centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).val)
      Matrix.fromBlocks (Matrix.diagonal A.diag) 0 0 (Matrix.diagonal A.diag) := by
  let A := centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).val)
  let D := Matrix.diagonal A.diag
  let X := Matrix.fromBlocks D 0 0 D
  let C := (centralRealCartanChange s hs).val.map (algebraMap ℝ ℂ)
  let Cinv := ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ ℂ)
  have hcomm : C * X = X * C :=
    repeatBlock_commute_realMixedChange (P) D (centralResidualCompact_diagonal_commute s hs F hF)
  have hcancel : C * Cinv = 1 := by
    have h := congrArg (fun Z : Matrix.symplecticGroup (Fin n) ℝ ↦
      Z.val.map (algebraMap ℝ ℂ)) (mul_inv_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one, Matrix.map_mul,
      Matrix.map_one _ (map_zero _) (map_one _)] using h
  rw [centralOrdinaryCompactComplexFiberPoint_matrix, centralOrdinaryCompactFiberOriginalMatrix]
  change C * Matrix.fromBlocks A 0 0 A * Cinv = X
  have ha : Matrix.fromBlocks A 0 0 A = X :=
    congrArg (fun Z : Matrix (Fin n) (Fin n) ℂ ↦ Matrix.fromBlocks Z 0 0 Z)
      (centralFiberAssembly_diagonal s hs _ hF)
  rw [ha]
  rw [hcomm, Matrix.mul_assoc, hcancel, Matrix.mul_one]

/-- The full complex change to the common Cartan also commutes with
the same residual diagonal matrix. -/
theorem centralResidualCompact_commonFrame_commute
    (F : K) (hF : ∀ q : Fin (n - s), q.val < s → (F q).val = 1) :
    let A := centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).val)
    let X := Matrix.fromBlocks (Matrix.diagonal A.diag) 0 0 (Matrix.diagonal A.diag)
    let S := (MixedCartanCoordinates.element (P)
      (centralPairedMatrix_transpose s hs) (centralPairedMatrix_square s hs)).val
    S * X = X * S := by
  let A := centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).val)
  let D := Matrix.diagonal A.diag
  let X := Matrix.fromBlocks D 0 0 D
  have hD := centralResidualCompact_diagonal_commute s hs F hF
  have hr := repeatBlock_commute_realMixedChange (P) D hD
  have hc := repeatBlock_commute_phaseChange ((P).map (algebraMap ℝ ℂ)) D hD
  rw [MixedCartanCoordinates.element_matrix]
  change (_ * _) * X = X * (_ * _)
  calc
    _ = (RealMixedCartan.change (P)).map (algebraMap ℝ ℂ) *
        (MixedCartanDiagonalization.change ((P).map (algebraMap ℝ ℂ)) * X) := Matrix.mul_assoc _ _ _
    _ = _ := by rw [hc, ← Matrix.mul_assoc, hr, Matrix.mul_assoc]

end ClassicalFPP.SectionFour
