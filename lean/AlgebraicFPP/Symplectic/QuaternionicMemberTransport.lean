import AlgebraicFPP.Symplectic.OrdinaryMemberTransport
import ClassicalFPP.SectionFiveQuaternionicOrdinaryReciprocity

/-! Normalized parameters with variable split element and finite coefficient. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)



def parameterMemberIso (χ : PairCharacter M)
    (ψ : PairCharacter N.parabolicData.parabolicPair)
    (e : ψ = χ.pullbackAlong N.parabolicData.projection
      N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint)
    (Z : Representations.{u} M) :
    P.ordinaryMember M N ψ Z ≅ P.ordinaryWithCoefficient M N (pairCharacterTwist χ Z) :=
  P.ordinaryMemberIso M N χ ψ e Z _ _ rfl rfl

def parameterMemberEval (ψ : PairCharacter N.parabolicData.parabolicPair)
    (Z : Representations.{u} M) {V : Type u} [AddCommGroup V] [Module ℂ V]
    (j : Z.V ≃ₗ[ℂ] V) :
    (P.ordinaryMember M N ψ Z).V →ₗ[ℂ] V :=
  P.ordinaryMemberEvaluation M N ψ Z _ rfl j

end ClassicalFPP.CartanPair

namespace ClassicalFPP.SectionFive
open ClassicalFPP.SectionSix
set_option quotPrecheck false
set_option maxRecDepth 4096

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

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData

abbrev quaternionicOrdinaryMemberIso := (P).parameterMemberIso (M) (N)

abbrev quaternionicOrdinaryMemberEvaluation := (P).parameterMemberEval (M) (N)

end ClassicalFPP.SectionFive
