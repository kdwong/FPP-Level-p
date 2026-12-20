import ClassicalFPP.SectionFourCentralOrdinaryPlaneIsotropic
import ClassicalFPP.SectionFourPlaneRationalPair

/-! Compatibility of the actual compact plane projection with the
original ordinary-Levi tangent inclusion. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "O" => planeOrthogonalCoordinateAlgebra

/-- The actual coordinate projection differentiates to the traceless
real plane projection with precisely its established normalization. -/
theorem centralOrdinaryPlaneIsotropicCoordinate_differential
    (q : Fin (n - s)) (hq : q.val < s) (D : AlgebraicGroupLieAlgebra ℂ B) :
    planeTracelessProjection
        ((centralOrdinaryPlaneCompactCoefficient s hs q hq).map (tangentFunctional B D)) =
      planeRationalPair.inclusion
        (coordinateTangentMap (centralOrdinaryPlaneIsotropicCoordinate s hs q hq) D) := by
  let f := centralOrdinaryPlaneIsotropicCoordinate s hs q hq
  let d := coordinateTangentMap f D
  let t := tangentFunctional B D
  let a := tangentFunctional O d (planeOrthogonalGenericMatrix 0 0)
  have he : planeOrthogonalGenericMatrix.map (tangentFunctional O d) =
      (planeOrthogonalGenericMatrix.map f).map t := by
    ext i j
    exact LinearMap.congr_fun (coordinateTangentMap_functional f D)
      (planeOrthogonalGenericMatrix i j)
  rw [centralOrdinaryPlaneIsotropicCoordinate_matrix,
    matrix_linearMap_mul_const, matrix_linearMap_const_mul] at he
  have hd : planeOrthogonalGenericMatrix.map (tangentFunctional O d) =
      Matrix.diagonal ![a, -a] := by
    obtain ⟨hb, hc, hd⟩ := planeOrthogonal_tangent_entries d
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hb
    · exact hc
    · exact hd
  change planeTracelessProjection
    ((centralOrdinaryPlaneCompactCoefficient s hs q hq).map t) = a • planeH
  exact planeIsotropicChange_traceless _ a (he.symm.trans hd)

section ActualPair

variable {j b : ℕ} (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The genuine compact tangent inclusion of the actual ordinary-Levi
pair agrees with the inclusion used by the constructed discrete plane. -/
theorem centralOrdinaryDerivedPlaneProjection_inclusion
    (q : Fin (n - s)) (hq : q.val < s) (D : AlgebraicGroupLieAlgebra ℂ B) :
    centralOrdinaryDerivedPlaneProjection s hs q hq
        ((centralOriginalOrdinaryFiberPair s hs hpos mu hmu hlen hform).inclusion D) =
      planeRationalPair.inclusion
        (coordinateTangentMap (centralOrdinaryPlaneIsotropicCoordinate s hs q hq) D) := by
  have he : centralOrdinaryPlaneLieProjection s hs q hq
      ((centralOriginalOrdinaryFiberPair s hs hpos mu hmu hlen hform).inclusion D) =
      (centralOrdinaryPlaneCompactCoefficient s hs q hq).map (tangentFunctional B D) := by
    ext i l
    rw [centralOrdinaryPlaneLieProjection_apply, centralOriginalOrdinaryFiberPair_inclusion]
    rfl
  change planeTracelessProjection
    (centralOrdinaryPlaneLieProjection s hs q hq
      ((centralOriginalOrdinaryFiberPair s hs hpos mu hmu hlen hform).inclusion D)) = _
  rw [he]
  exact centralOrdinaryPlaneIsotropicCoordinate_differential s hs q hq D

end ActualPair
end ClassicalFPP.SectionFour
