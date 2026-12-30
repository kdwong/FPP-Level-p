import ClassicalFPP.SectionSevenSpinTorus

/-! Restriction to selected rotation planes and their common half-turn. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 540000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {I J : Type} (j : J → I)

def restrictExponents : (I → ℤ) →+ (J → ℤ) where
  toFun u := u ∘ j
  map_zero' := rfl
  map_add' _ _ := rfl

def restrictTorus : DiagonalLaurentCoordinate I →ₐc[ℂ] DiagonalLaurentCoordinate J :=
  AddMonoidAlgebra.mapDomainBialgHom ℂ (restrictExponents j)

theorem restrictTorus_single (u : I → ℤ) (z : ℂ) :
    restrictTorus j (AddMonoidAlgebra.single u z) = AddMonoidAlgebra.single (u ∘ j) z :=
  AddMonoidAlgebra.mapDomainBialgHom_single (R := ℂ) (restrictExponents j) u z

theorem restrictTorus_tangent (k : J) :
    coordinateTangentMap (restrictTorus j) (diagonalLaurentTangent k) =
      diagonalLaurentTangent (j k) := by
  apply tangentFunctional_injective
  rw [coordinateTangentMap_functional,diagonalLaurentTangent_functional,
    diagonalLaurentTangent_functional]
  apply LinearMap.ext
  intro a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single u z =>
    change diagonalLaurentExponent k (restrictTorus j (AddMonoidAlgebra.single u z)) =
      diagonalLaurentExponent (j k) (AddMonoidAlgebra.single u z)
    rw [restrictTorus_single]
    simp [diagonalLaurentExponent, AddMonoidAlgebra.coeff_single]

theorem restrictTorus_halfTurn (k : J) :
    (halfTurn k).comp (restrictTorus j).toAlgHom = halfTurn (j k) := by
  apply AlgHom.ext
  intro a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single u z =>
    change halfTurn k (restrictTorus j (AddMonoidAlgebra.single u z)) =
      halfTurn (j k) (AddMonoidAlgebra.single u z)
    rw [restrictTorus_single]
    simp [halfTurn,AddMonoidAlgebra.lift_single]

end ClassicalFPP.SectionSeven
