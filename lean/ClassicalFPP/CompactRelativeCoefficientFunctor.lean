import ClassicalFPP.CompactPairExterior

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)

local notation "C" => compactPairRelativeChainComplex H P Q hP hi hB
local notation "M" => compactPairRelativeCoefficientChainMap H P Q hP hi hB
local notation "p" => compactPairRelativeChainProjection H P Q hP hi hB
local notation "F[" j "," f "]" => exteriorChainMap (LinearMap.id : g →ₗ[ℂ] g) (Representations.linearMap f) j

set_option maxHeartbeats 650000 in
/-- Relative compact chains form a functor in the coefficient module. -/
def compactPairRelativeCoefficientFunctor : Representations.{u} P ⥤ ChainComplex (ModuleCat.{u} ℂ) ℕ where
  obj := C
  map f := M f
  map_id Y := by
    apply HomologicalComplex.hom_ext
    intro j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := compactPairRelativeChainProjection_surjective H P Q hP hi hB Y j x
    change (((M (𝟙 Y)).f j).hom) (p Y j z) = p Y j z
    rw [compactPairRelativeCoefficientChainMap_projection]
    change p Y j (F[j, 𝟙 Y] z) = p Y j z
    rw [Representations.linearMap_id]
    delta exteriorChainMap
    rw [exteriorPower.map_id, TensorProduct.map_id]
    rfl
  map_comp {Y Y' Y''} f f' := by
    apply HomologicalComplex.hom_ext
    intro j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := compactPairRelativeChainProjection_surjective H P Q hP hi hB Y j x
    change (((M (f ≫ f')).f j).hom) (p Y j z) =
      (((M f').f j).hom) ((((M f).f j).hom) (p Y j z))
    rw [compactPairRelativeCoefficientChainMap_projection, compactPairRelativeCoefficientChainMap_projection,
      compactPairRelativeCoefficientChainMap_projection]
    change p Y'' j (F[j, f ≫ f'] z) = p Y'' j (F[j, f'] (F[j, f] z))
    rw [Representations.linearMap_comp]
    delta exteriorChainMap
    rw [exteriorPower.map_id, TensorProduct.map_map, LinearMap.id_comp]

end ClassicalFPP.LieCochain
