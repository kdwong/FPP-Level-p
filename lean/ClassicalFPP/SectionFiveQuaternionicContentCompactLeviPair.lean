import ClassicalFPP.SectionFiveQuaternionicContentStabilizerEquality
import ClassicalFPP.CompactRestrictionFunctor
import ClassicalFPP.ProductCoordinateTangent

/-! The original quaternionic pair restricted to the content centralizer. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

/-- The ambient original quaternionic Lie algebra with the compact
content centralizer acting through the original adjoint coaction. -/
def quaternionicContentCompactLeviAmbientPair
    (α : Weight p) (β : Weight q) :
    PairCoordinates (quaternionicContentCompactLeviCoordinateAlgebra α β) G where
  inclusion := (P).inclusion.comp
    (coordinateTangentMap (quaternionicContentCompactLeviRestriction α β).hom)
  adjoint := letI := (P).adjoint
    Corestrict (M := G) (quaternionicContentCompactLeviRestriction α β).hom.toCoalgHom

def quaternionicContentCompactLeviRestrictionPair
    (α : Weight p) (β : Weight q) :
    PairCoordinates.CompactRestriction (P).pairCoordinates
      (quaternionicContentCompactLeviAmbientPair α β) where
  coordinate := (quaternionicContentCompactLeviRestriction α β).hom
  tangent := coordinateTangentMap (quaternionicContentCompactLeviRestriction α β).hom
  inclusion_eq := rfl
  tangent_eq D :=
    (coordinateTangentMap_functional (quaternionicContentCompactLeviRestriction α β).hom D).symm
  adjoint_eq := rfl

theorem quaternionicContentCompactLeviAmbientPair_fixes_grading
    (α : Weight p) (β : Weight q) :
    (quaternionicContentCompactLeviAmbientPair α β).adjoint.coact
        (quaternionicContentGrading α β) =
      quaternionicContentGrading α β ⊗ₜ[ℂ]
        (1 : quaternionicContentCompactLeviCoordinateAlgebra α β) := by
  exact quaternionicContentCompactLeviAdjoint_fixes_grading α β

end ClassicalFPP.SectionFive
