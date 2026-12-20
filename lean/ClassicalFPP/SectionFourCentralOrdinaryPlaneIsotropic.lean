import ClassicalFPP.SectionFourCentralOrdinaryPlaneCompact
import ClassicalFPP.SectionFourPlaneIsotropicBasis

/-! The actual compact plane projection in the coordinates of the
constructed rational discrete-series representation. -/

noncomputable section

open CategoryTheory Module Matrix TauCeti.Comodule TauCeti.GeneralLinear
open Langlands.ClassicalAndExceptionalGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs

private def centralPlaneIsotropicGeneralLinearCoordinate
    (q : Fin (n - s)) (hq : q.val < s) : coordinateHopfAlgebra ℂ 2 →ₐc[ℂ] B := by
  letI := centralOrdinaryPlaneDefiningRepresentation s hs q hq
  exact coordinateBialgHom planeIsotropicBasis

private theorem centralPlaneIsotropicGeneralLinearCoordinate_matrix
    (q : Fin (n - s)) (hq : q.val < s) :
    (genericMatrix ℂ 2).map (centralPlaneIsotropicGeneralLinearCoordinate s hs q hq) =
      planeIsotropicChangeInverse.map (algebraMap ℂ B) *
        centralOrdinaryPlaneCompactCoefficient s hs q hq *
        planeIsotropicChange.map (algebraMap ℂ B) := by
  letI := centralOrdinaryPlaneDefiningRepresentation s hs q hq
  have he : (genericMatrix ℂ 2).map
      (centralPlaneIsotropicGeneralLinearCoordinate s hs q hq) =
        coefficientMatrix (C := B) planeIsotropicBasis := by
    ext i j
    change coordinateBialgHom planeIsotropicBasis (genericMatrix ℂ 2 i j) = _
    rw [genericMatrix_apply, coordinateBialgHom_X]
  rw [he, coefficientMatrix_change_basis (Pi.basisFun ℂ (Fin 2)) planeIsotropicBasis,
    planeIsotropicBasis_change, planeIsotropicBasis_change_inverse]
  erw [definingMatrixComodule_coefficients (centralOrdinaryPlaneCompactCoefficient s hs q hq)
    (centralOrdinaryPlaneCompactCoefficient_comul s hs q hq)
    (centralOrdinaryPlaneCompactCoefficient_counit s hs q hq)]

private theorem centralPlaneIsotropicGeneralLinearCoordinate_preserves
    (q : Fin (n - s)) (hq : q.val < s) :
    let Y := (genericMatrix ℂ 2).map
      (centralPlaneIsotropicGeneralLinearCoordinate s hs q hq)
    let J := planeOrthogonalIsotropicForm.map (algebraMap ℂ B)
    Y * J * Y.transpose = J := by
  dsimp only
  rw [centralPlaneIsotropicGeneralLinearCoordinate_matrix]
  exact planeIsotropicChange_preserves _
    (centralOrdinaryPlaneCompactCoefficient_orthogonal s hs q hq)

/-- The rational projection from the full actual compact ordinary Levi
to the orthogonal plane used by planeDiscreteRationalModule. Both
connected components of the plane group are retained. -/
def centralOrdinaryPlaneIsotropicCoordinate
    (q : Fin (n - s)) (hq : q.val < s) : planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B :=
  (bilinearStabilizerLift planeOrthogonalIsotropicForm
    (CommHopfAlgCat.ofHom (centralPlaneIsotropicGeneralLinearCoordinate s hs q hq))
    (centralPlaneIsotropicGeneralLinearCoordinate_preserves s hs q hq)).hom

/-- The full coordinate morphism is exactly conjugation of the actual
ordered fiber matrix by the specified isotropic basis. -/
theorem centralOrdinaryPlaneIsotropicCoordinate_matrix
    (q : Fin (n - s)) (hq : q.val < s) :
    planeOrthogonalGenericMatrix.map (centralOrdinaryPlaneIsotropicCoordinate s hs q hq) =
      planeIsotropicChangeInverse.map (algebraMap ℂ B) *
        centralOrdinaryPlaneCompactCoefficient s hs q hq *
        planeIsotropicChange.map (algebraMap ℂ B) := by
  change (bilinearStabilizerGenericMatrix planeOrthogonalIsotropicForm).map
    (bilinearStabilizerLift planeOrthogonalIsotropicForm
      (CommHopfAlgCat.ofHom (centralPlaneIsotropicGeneralLinearCoordinate s hs q hq))
      (centralPlaneIsotropicGeneralLinearCoordinate_preserves s hs q hq)).hom.toAlgHom = _
  exact (map_bilinearStabilizerGenericMatrix_lift planeOrthogonalIsotropicForm
    (CommHopfAlgCat.ofHom (centralPlaneIsotropicGeneralLinearCoordinate s hs q hq))
    (centralPlaneIsotropicGeneralLinearCoordinate_preserves s hs q hq)).trans
      (centralPlaneIsotropicGeneralLinearCoordinate_matrix s hs q hq)

end ClassicalFPP.SectionFour
