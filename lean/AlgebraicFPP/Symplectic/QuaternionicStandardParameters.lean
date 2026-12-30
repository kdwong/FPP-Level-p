import AlgebraicFPP.Symplectic.StandardMultiplicity
import ClassicalFPP.SectionFiveQuaternionicOrdinarySymmetricCoefficient
import ClassicalFPP.SectionFiveQuaternionicOrdinaryReciprocity
import ClassicalFPP.OrdinaryCompactMultiplicity

/-! The actual residual standard module and the Section 4 compact multiplicity reduction. -/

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

/-- The continuous parameter on the actual normalized induction datum,
pulled back through its prescribed Levi projection. -/
def quaternionicResidualOrdinaryStandardParameters (lam : Fin s → ℕ) (x : Fin s → ℝ) :
    PairCharacter (N).parabolicData.parabolicPair :=
  PairCharacter.finiteTrivialSum
    (fun i ↦ (quaternionicResidualOrdinaryLineParameter s m i (x i - (lam i : ℝ) / 2)).pullbackAlong
      (N).parabolicData.projection (N).parabolicData.projection_inclusion
        (N).parabolicData.projection_adjoint) (fun _ ↦ rfl)

theorem quaternionicResidualOrdinaryStandardParameters_value
    (lam : Fin s → ℕ) (x : Fin s → ℝ) :
    ((quaternionicResidualOrdinaryStandardParameters s m lam x).value : B) = 1 := rfl


end ClassicalFPP.SectionFive
