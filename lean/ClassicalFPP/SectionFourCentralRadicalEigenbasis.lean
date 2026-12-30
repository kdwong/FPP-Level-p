import SharedGK.Modules.Basic
import AlgebraicFPP.TensorEigenprojection
import ClassicalFPP.SectionFourCentralPlaneRadicalBasis
import ClassicalFPP.SectionFourCentralRadicalPlaneCoaction
import ClassicalFPP.TensorLinearEquivCoordinates
import ClassicalFPP.SectionFourRationalEigenDeterminant

/-! The rational eigenbasis and determinant of the actual relative
nilradical, with the full compact coordinate algebra retained. -/

noncomputable section

open Matrix Module LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "I" => centralPairedFiberIndices n s
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs
local notation "N" => centralOriginalCommonCartanRelativeData s hs hpos mu hmu hlen hform
local notation "F" => centralOriginalRadicalFiberCoordinates s hs hpos mu hmu hlen hform
local notation "r" => centralOriginalCommonOrdinaryComplexRestriction s hs mu
local notation "basis" => centralOriginalPlaneRadicalBasis s hs hpos mu hmu hlen hform

theorem centralOriginalRadicalPlaneProjection_basis (i q : I) :
    centralOriginalRadicalPlaneProjection s hs hpos mu hmu hlen hform i.val i.property
      ((basis) q) = if i = q then planeE else 0 := by
  rw [centralOriginalPlaneRadicalBasis_apply]
  have hF : (F) (centralOriginalPlaneRadicalVector s hs hpos mu hmu hlen hform
      q.val q.property) = centralOrdinaryPositivePlaneFiber s hs q.val q.property := by
    apply (E).injective
    exact (centralOriginalRadicalFiberCoordinates_embedding s hs hpos mu hmu hlen hform _).trans
      (centralOriginalPlaneRadicalVector_embedding s hs hpos mu hmu hlen hform q.val q.property)
  change centralOrdinaryDerivedPlaneProjection s hs i.val i.property ((F) _) = _
  rw [hF, centralOrdinaryPositivePlaneFiber_projection]
  simp only [Subtype.val_inj]

theorem centralOriginalPlaneRadicalBasis_coaction (q : I) :
    (N).radical.coact ((basis) q) = (basis) q ⊗ₜ[ℂ]
      (((r) (centralOrdinaryPlaneIsotropicCoordinate s hs q.val q.property
        (planeOrthogonalGenericMatrix 0 0))) ^ 2) := by
  let e := centralOriginalRadicalCoordinateEquiv s hs hpos mu hmu hlen hform
  have he : e ((basis) q) = Pi.single q 1 := by
    rw [centralOriginalPlaneRadicalBasis_apply]
    exact centralOriginalRadicalCoefficients_vector s hs hpos mu hmu hlen hform q
  let ell : planeLie →ₗ[ℂ] ℂ :=
    (LinearMap.proj 1).comp ((LinearMap.proj 0).comp planeIsotropicLieMatrix)
  let p := fun i : I ↦ centralOriginalRadicalPlaneProjection s hs hpos mu hmu hlen hform i.val i.property
  let d := fun i : I ↦ (corestrictRationalComodule (r).toCoalgHom
    (coordinateRestrictedPair planeRationalPair
      (centralOrdinaryPlaneIsotropicCoordinate s hs i.val i.property)).adjoint).coact
  have hell : ell planeE = 1 := by
    change planeIsotropicLieMatrix planeE 0 1 = 1
    rw [planeIsotropicLieMatrix_E]
    rfl
  exact tensor_eigen_of_projections e p ell d q ((basis) q) planeE _ _ he hell
    (fun _ ↦ rfl) (fun i ↦ centralOriginalRadicalPlaneProjection_basis s hs hpos mu hmu hlen hform i q)
    (fun i ↦ LinearMap.congr_fun
      (centralOriginalRadicalPlaneProjection_coaction s hs hpos mu hmu hlen hform
        i.val i.property) ((basis) q))
    (centralOriginalCommonPlane_positiveRoot_coaction s hs hpos mu hmu hlen hform q.val q.property)

/-- The actual nilradical determinant is the product of the positive
plane diagonal characters squared. -/
theorem centralOriginalCartanRadical_determinant_value :
    ((N).determinant.value : T) = ∏ q : I,
      ((r) (centralOrdinaryPlaneIsotropicCoordinate s hs q.val q.property
        (planeOrthogonalGenericMatrix 0 0))) ^ 2 := by
  change pairDeterminantCoefficient (N).radical ^ 1 = _
  rw [pow_one]
  exact pairDeterminantCoefficient_eq_prod_eigenbasis (N).radical (basis) _
    (centralOriginalPlaneRadicalBasis_coaction s hs hpos mu hmu hlen hform)

end ClassicalFPP.SectionFour
