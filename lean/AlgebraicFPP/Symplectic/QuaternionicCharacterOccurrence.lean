import ClassicalFPP.SectionFiveQuaternionicOrdinaryRestriction
import AlgebraicFPP.Symplectic.OrdinaryCompactRestrictionGeometry
import ClassicalFPP.SectionFiveQuaternionicOrdinaryReciprocity
/-! Compact occurrences for the quaternionic ordinary parabolic, uniformly in its split element. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "q" => quaternionicResidualOrdinaryParabolic s m d
local notation "A" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

private local instance : (M).Presentation := quaternionicResidualOrdinaryLeviPresentation s m d

private theorem characterData_relative :
    (N).parabolicData = quaternionicResidualOrdinaryRelativeData s m d := rfl

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData

local notation "H₀" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "r₀" => (quaternionicLieCentralizerRestriction (s + m) s H₀).hom

theorem quaternionicResidualCharacterOccurrence :
    (P).CharacterOccurrence M N (r₀) :=
  (P).character_occurrence_of_relative M (N)
    (quaternionicResidualOrdinaryRelativeData s m d) (characterData_relative s m d)
    (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s)
    (quaternionicResidualOrdinaryParabolic_compact_sum s m d)
    (quaternionicResidualOrdinaryParabolic_tangent_intersection s m d) (r₀) rfl

end ClassicalFPP.SectionFive
