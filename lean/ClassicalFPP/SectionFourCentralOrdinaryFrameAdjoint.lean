import ClassicalFPP.SectionFourCentralOrdinaryFactorAdjoint
import ClassicalFPP.MatrixScalarExtension

/-! The universal adjoint coaction in the actual real split frame.
All identities hold in the full compact coordinate algebra. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "Idx" => Fin n ⊕ Fin n
local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "M" => centralOriginalOrdinaryComplexGenericMatrix s hs

private def originalSymplecticMatrixLinear : g →ₗ[ℂ] Matrix Idx Idx ℂ :=
  (LieAlgebra.Symplectic.sp (Fin n) ℂ).incl.toLinearMap.comp
    (symplecticComplexification (I := Fin n)).toLinearMap

/-- The matrix of an element in the established real split frame. -/
def centralRealSplitMatrixLinear : g →ₗ[ℂ] Matrix Idx Idx ℂ :=
  (LieAlgebra.Symplectic.sp (Fin n) ℂ).incl.toLinearMap.comp
    (centralRealSplitCoordinates s hs).toLinearMap

private theorem original_matrix_coaction (X : g) :
    matrixScalarExtension (originalSymplecticMatrixLinear (n := n))
        ((centralOriginalOrdinaryAmbientPair s hs).adjoint.coact X) =
      (M) * (symplecticComplexification X).val.map (algebraMap ℂ B) * (M).transpose := by
  ext i j
  change TensorProduct.lid ℂ B ((originalLieMatrixEntry n i j).rTensor B
    ((centralOriginalOrdinaryAmbientPair s hs).adjoint.coact X)) = _
  exact (originalLeftComponent_eq_lid (originalLieMatrixEntry n i j)
    ((centralOriginalOrdinaryAmbientPair s hs).adjoint.coact X)).symm.trans
      (centralOriginalOrdinaryAdjoint_coefficient s hs X i j)

/-- Scalar extension of the actual adjoint coaction is conjugation by
the generic compact matrix, followed by the fixed real change of frame. -/
theorem centralRealSplitMatrixLinear_coaction (X : g) :
    let C : Matrix Idx Idx ℂ := (centralRealCartanChange s hs).val.map (algebraMap ℝ ℂ)
    let Cinv : Matrix Idx Idx ℂ := ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ ℂ)
    matrixScalarExtension (centralRealSplitMatrixLinear s hs)
        ((centralOriginalOrdinaryAmbientPair s hs).adjoint.coact X) =
      Cinv.map (algebraMap ℂ B) *
        ((M) * (symplecticComplexification X).val.map (algebraMap ℂ B) * (M).transpose) *
          C.map (algebraMap ℂ B) := by
  dsimp only
  rw [matrixScalarExtension_constant_mul (originalSymplecticMatrixLinear (n := n))
    (centralRealSplitMatrixLinear s hs)
    (((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ ℂ))
    ((centralRealCartanChange s hs).val.map (algebraMap ℝ ℂ))
    (fun Y ↦ centralRealSplitCoordinates_matrix s hs Y)]
  rw [original_matrix_coaction]

set_option backward.isDefEq.respectTransparency.types true in
/-- In the real split frame, the universal rational adjoint coaction
is conjugation by the universal compact matrix in that same frame. -/
theorem centralRealSplitMatrixLinear_coaction_conjugation (X : g) :
    let C : Matrix Idx Idx ℂ := (centralRealCartanChange s hs).val.map (algebraMap ℝ ℂ)
    let Cinv : Matrix Idx Idx ℂ := ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ ℂ)
    let K : Matrix Idx Idx B := Cinv.map (algebraMap ℂ B) * (M) * C.map (algebraMap ℂ B)
    matrixScalarExtension (centralRealSplitMatrixLinear s hs)
        ((centralOriginalOrdinaryAmbientPair s hs).adjoint.coact X) =
      K * (centralRealSplitMatrixLinear s hs X).map (algebraMap ℂ B) * K.transpose := by
  let C : Matrix Idx Idx ℂ := (centralRealCartanChange s hs).val.map (algebraMap ℝ ℂ)
  let Cinv : Matrix Idx Idx ℂ := ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ ℂ)
  have hC : C.transpose * C = 1 := by
    have h := congrArg (fun Z : Matrix Idx Idx ℝ ↦ Z.map (algebraMap ℝ ℂ))
      (centralRealCartanChange_orthogonal s hs)
    simpa only [Matrix.map_mul, Matrix.transpose_map,
      Matrix.map_one _ (map_zero _) (map_one _)] using h
  have hCC : C * C.transpose = 1 := mul_eq_one_comm.mp hC
  have hi0 : ((centralRealCartanChange s hs)⁻¹).val =
      (centralRealCartanChange s hs).val.transpose := by
    change ((RealMixedCartan.element (centralPairedMatrix s hs)
      (centralPairedMatrix_transpose s hs) (centralPairedMatrix_square s hs))⁻¹).val =
        (RealMixedCartan.change (centralPairedMatrix s hs)).transpose
    rw [RealMixedCartan.element_inverse, RealMixedCartan.change_transpose
      _ (centralPairedMatrix_transpose s hs)]
  have hi : Cinv = C.transpose := by
    have h := congrArg (fun Z : Matrix Idx Idx ℝ ↦ Z.map (algebraMap ℝ ℂ)) hi0
    simpa only [Matrix.transpose_map] using h
  let Cb : Matrix Idx Idx B := C.map (algebraMap ℂ B)
  have hCb : Cb * Cb.transpose = 1 := by
    have h := congrArg (fun Z : Matrix Idx Idx ℂ ↦ Z.map (algebraMap ℂ B)) hCC
    simpa only [Matrix.map_mul, Matrix.transpose_map,
      Matrix.map_one _ (map_zero _) (map_one _)] using h
  have he : (centralRealSplitMatrixLinear s hs X).map (algebraMap ℂ B) =
      Cinv.map (algebraMap ℂ B) *
        (symplecticComplexification X).val.map (algebraMap ℂ B) * Cb := by
    change ((centralRealSplitCoordinates s hs X).val).map (algebraMap ℂ B) = _
    rw [centralRealSplitCoordinates_matrix, Matrix.map_mul, Matrix.map_mul]
  change matrixScalarExtension (centralRealSplitMatrixLinear s hs)
      ((centralOriginalOrdinaryAmbientPair s hs).adjoint.coact X) =
    (Cinv.map (algebraMap ℂ B) * (M) * Cb) *
      (centralRealSplitMatrixLinear s hs X).map (algebraMap ℂ B) *
        (Cinv.map (algebraMap ℂ B) * (M) * Cb).transpose
  have hiB : Cinv.map (algebraMap ℂ B) = Cb.transpose := by
    rw [hi, Matrix.transpose_map]
  calc
    _ = Cinv.map (algebraMap ℂ B) *
        ((M) * (symplecticComplexification X).val.map (algebraMap ℂ B) * (M).transpose) * Cb :=
      centralRealSplitMatrixLinear_coaction s hs X
    _ = Cb.transpose *
        ((M) * (symplecticComplexification X).val.map (algebraMap ℂ B) * (M).transpose) * Cb :=
      congrArg (fun Z : Matrix Idx Idx B ↦ Z *
        ((M) * (symplecticComplexification X).val.map (algebraMap ℂ B) * (M).transpose) * Cb) hiB
    _ = (Cb.transpose * (M) * Cb) *
        (Cb.transpose * (symplecticComplexification X).val.map (algebraMap ℂ B) * Cb) *
          (Cb.transpose * (M) * Cb).transpose :=
      orthogonal_frame_conjugation Cb (M)
        ((symplecticComplexification X).val.map (algebraMap ℂ B)) hCb
    _ = _ := by rw [← hiB, ← he]

end ClassicalFPP.SectionFour
