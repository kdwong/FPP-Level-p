import ClassicalFPP.SectionFourPlaneIsotropicBasis
import ClassicalFPP.SectionFourPlaneDiscreteRationalCompact
import ClassicalFPP.RationalCoefficientBasisChange

/-! The rational orthogonal-plane coordinate associated with an
orthogonal defining matrix. -/

noncomputable section

open CategoryTheory Module Matrix TauCeti.Comodule TauCeti.GeneralLinear
open Langlands.ClassicalAndExceptionalGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] (X : Matrix (Fin 2) (Fin 2) B)
  (hΔ : ∀ i j, Coalgebra.comul (R := ℂ) (X i j) = ∑ k, X i k ⊗ₜ[ℂ] X k j)
  (hε : ∀ i j, Coalgebra.counit (R := ℂ) (X i j) = if i = j then 1 else 0)

private abbrev definingCoaction : TauCeti.Comodule ℂ B (Fin 2 → ℂ) :=
  definingMatrixComodule X hΔ hε

private def isotropicGeneralLinearCoordinate : coordinateHopfAlgebra ℂ 2 →ₐc[ℂ] B := by
  letI := definingCoaction X hΔ hε
  exact coordinateBialgHom planeIsotropicBasis

private theorem isotropicGeneralLinearCoordinate_matrix :
    (genericMatrix ℂ 2).map (isotropicGeneralLinearCoordinate X hΔ hε) =
      planeIsotropicChangeInverse.map (algebraMap ℂ B) * X *
        planeIsotropicChange.map (algebraMap ℂ B) := by
  let _ := definingCoaction X hΔ hε
  have he : (genericMatrix ℂ 2).map (isotropicGeneralLinearCoordinate X hΔ hε) =
      coefficientMatrix (C := B) planeIsotropicBasis := by
    ext i j
    change coordinateBialgHom planeIsotropicBasis (genericMatrix ℂ 2 i j) = _
    rw [genericMatrix_apply, coordinateBialgHom_X]
  rw [he, coefficientMatrix_change_basis (Pi.basisFun ℂ (Fin 2)) planeIsotropicBasis,
    planeIsotropicBasis_change, planeIsotropicBasis_change_inverse]
  erw [definingMatrixComodule_coefficients X hΔ hε]

private theorem isotropicGeneralLinearCoordinate_preserves (hX : X.transpose * X = 1) :
    let Y := (genericMatrix ℂ 2).map (isotropicGeneralLinearCoordinate X hΔ hε)
    let J := planeOrthogonalIsotropicForm.map (algebraMap ℂ B)
    Y * J * Y.transpose = J := by
  dsimp only
  rw [isotropicGeneralLinearCoordinate_matrix]
  exact planeIsotropicChange_preserves X hX

/-- An orthogonal rational defining matrix gives the coordinate map
to the full orthogonal plane in the isotropic basis. -/
def orthogonalPlaneCoordinateOfMatrix (hX : X.transpose * X = 1) :
    planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B :=
  (bilinearStabilizerLift planeOrthogonalIsotropicForm
    (CommHopfAlgCat.ofHom (isotropicGeneralLinearCoordinate X hΔ hε))
    (isotropicGeneralLinearCoordinate_preserves X hΔ hε hX)).hom

theorem orthogonalPlaneCoordinateOfMatrix_matrix (hX : X.transpose * X = 1) :
    planeOrthogonalGenericMatrix.map (orthogonalPlaneCoordinateOfMatrix X hΔ hε hX) =
      planeIsotropicChangeInverse.map (algebraMap ℂ B) * X *
        planeIsotropicChange.map (algebraMap ℂ B) :=
  (map_bilinearStabilizerGenericMatrix_lift planeOrthogonalIsotropicForm
    (CommHopfAlgCat.ofHom (isotropicGeneralLinearCoordinate X hΔ hε))
    (isotropicGeneralLinearCoordinate_preserves X hΔ hε hX)).trans
      (isotropicGeneralLinearCoordinate_matrix X hΔ hε)

end ClassicalFPP.SectionFour.RealPlane
