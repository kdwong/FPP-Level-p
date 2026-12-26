import ClassicalFPP.SectionFiveQuaternionicCompactTangent
import ClassicalFPP.SectionFiveMinusculeCoroots
import ClassicalFPP.DiagonalLaurentTangent
import ClassicalFPP.ProductCoordinateTangent
import ClassicalFPP.RetainedSymplecticDiagonalTorus

/-! The original quaternionic compact Cartan torus and its coordinate tangents. -/

noncomputable section
open Matrix LieAlgebra Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ)
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r
local notation "T" => DiagonalLaurentCoordinate (Fin r)

/-- Restriction of the original compact coordinates to the symplectic Cartan torus. -/
def quaternionicCompactDiagonalCoordinate : B →ₐc[ℂ] T :=
  (symplecticDiagonalTorusCoordinates ℂ r).hom.comp
    (quaternionicCompactSymplecticHopfEquiv r).symm.toBialgHom

theorem quaternionicCompactDiagonalCoordinate_matrix :
    toSymplecticBlocks r T ((quaternionicCompactUniversal r).val.map
      (quaternionicCompactDiagonalCoordinate r)) = symplecticUniversalDiagonal ℂ r := by
  change toSymplecticBlocks r T (((quaternionicCompactUniversal r).val.map
    (quaternionicCompactReverseHom r)).map (symplecticDiagonalTorusCoordinates ℂ r).hom.toAlgHom) = _
  rw [quaternionicCompactReverseHom_upper, ← toSymplecticBlocks_map]
  exact symplecticDiagonalTorus_generic ℂ r

/-- The coordinate tangent is the prescribed diagonal symplectic Cartan element. -/
theorem quaternionicCompactDiagonalCoordinate_tangent (i : Fin r) :
    quaternionicCompactDefiningLieEquiv r
      (coordinateTangentMap (quaternionicCompactDiagonalCoordinate r) (diagonalLaurentTangent i)) =
      (minusculeDiagonal (Pi.single i 1)).val := by
  apply Subtype.ext
  change quaternionicCompactDefiningMatrixLieHom r
    (coordinateTangentMap (quaternionicCompactDiagonalCoordinate r) (diagonalLaurentTangent i)) = _
  rw [quaternionicCompactDefiningMatrixLieHom_apply, coordinateTangentMap_functional,
    diagonalLaurentTangent_functional]
  change (toSymplecticBlocks r T ((quaternionicCompactUniversal r).val.map
    (quaternionicCompactDiagonalCoordinate r))).map (diagonalLaurentExponent i) = _
  rw [quaternionicCompactDiagonalCoordinate_matrix]
  ext (j | j) (k | k) <;> by_cases hjk : j = k <;>
    simp [symplecticUniversalDiagonal, symplecticDiagonalWeight, minusculeDiagonal,
      ClassicalFPP.SectionFour.symplecticLevi, ClassicalFPP.SectionFour.symplecticLeviMatrix,
      Matrix.diagonal_apply, Matrix.fromBlocks, Pi.single_apply, hjk,
      diagonalLaurentExponent_single, eq_comm]

end ClassicalFPP.SectionFive
