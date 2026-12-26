import ClassicalFPP.DiagonalLaurentFrontRestriction
import ClassicalFPP.DiagonalLaurentTangent
import ClassicalFPP.ProductCoordinateTangent

/-! The differential of inclusion of the first coordinates of a diagonal torus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

/-- The coordinate tangent of the first s-coordinate inclusion is the
same coordinate tangent in the larger torus. -/
theorem diagonalLaurentFrontRestriction_tangent (s m : ℕ) (i : Fin s) :
    coordinateTangentMap (diagonalLaurentFrontRestriction s m) (diagonalLaurentTangent i) =
      diagonalLaurentTangent (i.castAdd m) := by
  apply tangentFunctional_injective
  rw [coordinateTangentMap_functional, diagonalLaurentTangent_functional,
    diagonalLaurentTangent_functional]
  apply LinearMap.ext
  intro a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single β c =>
    have hm : diagonalLaurentFrontRestriction s m (AddMonoidAlgebra.single β c) =
        AddMonoidAlgebra.single (fun j ↦ β (j.castAdd m)) c := by
      simp [diagonalLaurentFrontRestriction]
    change diagonalLaurentExponent i
      (diagonalLaurentFrontRestriction s m (AddMonoidAlgebra.single β c)) =
        diagonalLaurentExponent (i.castAdd m) (AddMonoidAlgebra.single β c)
    rw [hm]
    simp [diagonalLaurentExponent, AddMonoidAlgebra.coeff_single]

end ClassicalFPP
