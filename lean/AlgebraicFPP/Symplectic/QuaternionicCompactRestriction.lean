import ClassicalFPP.SectionFiveQuaternionicOrdinaryStandardModule
import AlgebraicFPP.Symplectic.QuaternionicCharacterMultiplicities
import AlgebraicFPP.Symplectic.ParameterCompactRestriction

/-! The compact multiplicities at all real exponents in the quaternionic standard series. -/

noncomputable section
open ClassicalFPP.SectionFour TauCeti.Comodule
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "A" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (M).Presentation := quaternionicResidualOrdinaryLeviPresentation s m d

theorem quaternionicResidualOrdinaryStandardParameters_trivial
    (lam : Fin s → ℕ) (x : Fin s → ℝ) :
    (P).TrivialParameterRestriction M N
      (quaternionicResidualOrdinaryStandardParameters s m lam x) := rfl

theorem quaternionicResidualOrdinaryStandardParameters_multiplicities
    (lam : Fin s → ℕ) (x : Fin s → ℝ) :
    ∀ Z : Representations.{0} M, (P).AllCompactMultiplicities M N
      (quaternionicResidualOrdinaryStandardParameters s m lam x) Z :=
  (P).multiplicities_at_parameter M N (quaternionicResidualOrdinaryStandardParameters s m lam x)
    (quaternionicResidualCharacterMultiplicities s m d)
    (quaternionicResidualOrdinaryStandardParameters_trivial s m lam x)

end ClassicalFPP.SectionFive
