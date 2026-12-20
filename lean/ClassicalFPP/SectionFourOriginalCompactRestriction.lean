import ClassicalFPP.SectionFourOriginalDefiningPair
import ClassicalFPP.SectionFourCompactLeviComplexification
import ClassicalFPP.ProductCoordinateTangent
import ClassicalFPP.CompactRestrictionFunctor

noncomputable section
open Matrix LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ) (c : Fin r → ℝ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "L" => compactLeviCoordinateAlgebra r c
local notation "A" => ℂ ⊗[ℝ] K
local notation "B" => ℂ ⊗[ℝ] L
local notation "Idx" => Fin r ⊕ Fin r
local notation "spR" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "g" => ℂ ⊗[ℝ] spR

local instance : IsKilling ℝ spR := Langlands.RealCoveringGroups.isKilling_sp

/-- The original ambient symplectic Lie algebra with its actual compact Levi group. -/
def originalCompactLeviAmbientPair : AlgebraicPair B g where
  inclusion := (originalSymplecticCartanPair r).inclusion.comp
    (coordinateTangentMap (compactLeviComplexRestriction r c))
  adjoint := letI := compactOriginalAdjoint r
    Corestrict (M := g) (compactLeviComplexRestriction r c).toCoalgHom

def originalCompactLeviRestriction : AlgebraicPair.CompactRestriction
    (originalSymplecticCartanPair r).algebraicPair (originalCompactLeviAmbientPair r c) where
  coordinate := compactLeviComplexRestriction r c
  tangent := coordinateTangentMap (compactLeviComplexRestriction r c)
  inclusion_eq := rfl
  tangent_eq D := (coordinateTangentMap_functional (compactLeviComplexRestriction r c) D).symm
  adjoint_eq := rfl

/-- The original defining representation restricted to the original compact Levi. -/
def originalCompactLeviDefiningPairModule : PairModule (originalCompactLeviAmbientPair r c) :=
  PairModule.restrictCompact (originalCompactLeviRestriction r c)
    (originalSymplecticDefiningPairModule r)

instance originalCompactLeviDefiningPairModule_finite :
    FiniteDimensional ℂ (originalCompactLeviDefiningPairModule r c).V :=
  inferInstanceAs (FiniteDimensional ℂ (Idx → ℂ))

theorem originalCompactLeviDefiningPairModule_action (X : g) :
    LinearMap.toMatrixAlgEquiv' ((originalCompactLeviDefiningPairModule r c).action X) =
      (symplecticComplexification X).val :=
  originalSymplecticDefiningPairModule_action r X

theorem originalCompactLeviDefiningPairModule_compact (f : B →ₐ[ℂ] ℂ) :
    LinearMap.toMatrixAlgEquiv' (atPoint f (originalCompactLeviDefiningPairModule r c).coaction) =
      (compactLeviComplexDefiningMatrix r c).map f := by
  have he : atPoint f (originalCompactLeviDefiningPairModule r c).coaction =
      atPoint (f.comp (compactLeviComplexRestriction r c).toAlgHom)
        (originalSymplecticDefiningPairModule r).coaction := by
    apply LinearMap.ext
    intro v
    change LinearMap.tensorComponent f.toLinearMap
      (TensorProduct.map LinearMap.id (compactLeviComplexRestriction r c).toCoalgHom.toLinearMap
        ((originalSymplecticDefiningPairModule r).coaction.coact v)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl
  rw [he, originalSymplecticDefiningPairModule_compact,
    compactLeviComplexDefiningMatrix_restriction, Matrix.map_map]
  rfl

end ClassicalFPP.SectionFour
