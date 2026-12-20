import ClassicalFPP.SectionFourCentralRealSplitCoordinates
import ClassicalFPP.SectionFourCentralFiberMatrixAction
import ClassicalFPP.SectionFourOriginalStabilizerCoefficients

/-! Universal coefficients of the full compact ordinary-Levi adjoint action. -/

noncomputable section

open Matrix LieAlgebra ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "B" => ℂ ⊗[ℝ] O
local notation "Idx" => Fin n ⊕ Fin n
local notation "M" => centralOriginalOrdinaryComplexGenericMatrix s hs

/-- The actual rational adjoint coaction is conjugation by the full
generic compact ordinary-Levi matrix, over its coordinate algebra. -/
theorem centralOriginalOrdinaryAdjoint_coefficient
    (X : g) (i j : Idx) :
    originalLeftComponent (originalLieMatrixEntry n i j)
        ((centralOriginalOrdinaryAmbientPair s hs).adjoint.coact X) =
      ((M) * (symplecticComplexification X).val.map (algebraMap ℂ B) *
        (M).transpose) i j := by
  let f := centralOriginalOrdinaryComplexRestriction s hs
  change originalLeftComponent (originalLieMatrixEntry n i j)
      (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap
        ((compactOriginalAdjoint n).coact X)) = _
  rw [originalLeftComponent_map, compactOriginalAdjoint_coefficient]
  have hX : ((symplecticComplexification X).val.map
      (algebraMap ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n))).map f.toAlgHom =
        (symplecticComplexification X).val.map (algebraMap ℂ B) := by
    ext k l
    exact f.toAlgHom.commutes _
  change ((compactComplexDefiningMatrix n *
      (symplecticComplexification X).val.map
        (algebraMap ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)) *
      (compactComplexDefiningMatrix n).transpose).map f.toAlgHom) i j = _
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hX,
    ← centralOriginalOrdinaryComplexGenericMatrix_restriction]

/-- Evaluation of the actual restricted adjoint coaction at any complex
point is matrix conjugation, including all compact components. -/
theorem centralOriginalOrdinaryAdjoint_atPoint_matrix
    (p : B →ₐ[ℂ] ℂ) (X : g) :
    (symplecticComplexification
      (atPoint p (centralOriginalOrdinaryAmbientPair s hs).adjoint X)).val =
        (M).map p * (symplecticComplexification X).val * ((M).map p).transpose := by
  ext i j
  have hc := originalLeftComponent_contraction (originalLieMatrixEntry n i j)
    p.toLinearMap ((centralOriginalOrdinaryAmbientPair s hs).adjoint.coact X)
  change p (originalLeftComponent (originalLieMatrixEntry n i j)
      ((centralOriginalOrdinaryAmbientPair s hs).adjoint.coact X)) =
    (symplecticComplexification
      (atPoint p (centralOriginalOrdinaryAmbientPair s hs).adjoint X)).val i j at hc
  rw [← hc, centralOriginalOrdinaryAdjoint_coefficient]
  have hX : ((symplecticComplexification X).val.map (algebraMap ℂ B)).map p =
      (symplecticComplexification X).val := by
    ext k l
    exact p.commutes _
  change (((M) * (symplecticComplexification X).val.map (algebraMap ℂ B) *
    (M).transpose).map p) i j = _
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hX]

end ClassicalFPP.SectionFour
