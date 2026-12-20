import ClassicalFPP.SectionFourCentralOrdinaryCompactEqualBlocks

/-! Orthogonality of the actual positive ordinary-Levi block. -/

noncomputable section

open Matrix
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

/-- The generic compact ordinary-Levi matrix remains orthogonal in the
real mixed Cartan frame. -/
theorem centralOriginalOrdinaryCompact_frame_orthogonal :
    let O := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
    let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
      (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
    let Cinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
    let X := Cinv * centralOriginalOrdinaryGenericMatrix s hs * C
    X.transpose * X = 1 := by
  let O := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
  let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
  let Cinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
  let M := centralOriginalOrdinaryGenericMatrix s hs
  have hleft : C * Cinv = 1 := by
    change (centralRealCartanChange s hs).val.map (algebraMap ℝ O) *
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O) = 1
    rw [← Matrix.map_mul]
    have he := congrArg (fun X : Matrix.symplecticGroup (Fin n) ℝ ↦
      X.val.map (algebraMap ℝ O))
        (mul_inv_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one,
      Matrix.map_one (algebraMap ℝ O) (map_zero _) (map_one _)] using he
  have hC : C.transpose * C = 1 := by
    have he := congrArg
      (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦
        X.map (algebraMap ℝ O))
      (centralRealCartanChange_orthogonal s hs)
    simpa only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_one
      (algebraMap ℝ O) (map_zero _) (map_one _), C] using he
  have hCinv : Cinv = C.transpose := by
    calc
      Cinv = 1 * Cinv := (Matrix.one_mul _).symm
      _ = (C.transpose * C) * Cinv := by rw [hC]
      _ = C.transpose := by rw [Matrix.mul_assoc, hleft, Matrix.mul_one]
  have hCinvO : Cinv.transpose * Cinv = 1 := by
    rw [hCinv, Matrix.transpose_transpose]
    simpa only [hCinv] using hleft
  have hM : M.transpose * M = 1 :=
    centralOriginalOrdinaryGenericMatrix_orthogonal s hs
  change (Cinv * M * C).transpose * (Cinv * M * C) = 1
  calc
    (Cinv * M * C).transpose * (Cinv * M * C) =
        C.transpose * M.transpose * (Cinv.transpose * Cinv) * M * C := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = C.transpose * (M.transpose * M) * C := by rw [hCinvO]; simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
    _ = 1 := by rw [hM, Matrix.mul_one, hC]

/-- The positive block of the generic compact ordinary-Levi matrix is
orthogonal over the full rational coordinate algebra. -/
theorem centralOriginalOrdinaryCompact_positive_orthogonal :
    let O := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
    let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
      (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
    let Cinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
    let A := (Cinv * centralOriginalOrdinaryGenericMatrix s hs * C).toBlocks₁₁
    A.transpose * A = 1 := by
  let O := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
  let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
  let Cinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
  let X := Cinv * centralOriginalOrdinaryGenericMatrix s hs * C
  let A := X.toBlocks₁₁
  have hX : X.transpose * X = 1 :=
    centralOriginalOrdinaryCompact_frame_orthogonal s hs
  have hrep : X = Matrix.fromBlocks A 0 0 A :=
    centralOriginalOrdinaryCompact_repeated_positive_block s hs
  rw [hrep] at hX
  have h1 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O).toBlocks₁₁ = 1 := by
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have h := congrArg Matrix.toBlocks₁₁ hX
  rw [h1] at h
  simpa only [Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.zero_mul, Matrix.mul_zero, add_zero] using h

end ClassicalFPP.SectionFour
