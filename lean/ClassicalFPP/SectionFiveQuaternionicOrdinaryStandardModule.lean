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

/-- Normalized ordinary induction from the actual finite symmetric
coefficient and the compensating trace parameters. -/
def quaternionicResidualOrdinaryStandardModule (lam : Fin s → ℕ) (x : Fin s → ℝ) :
    GKModule (P).pairCoordinates :=
  ((N).parameterFunctor (quaternionicResidualOrdinaryStandardParameters s m lam x)
    (P).preservesBracket).obj (quaternionicResidualOrdinarySymmetricCoefficient s m lam)

/-- The compact multiplicity in the actual standard module equals the
dimension of the intertwiner space to its original finite inducing coefficient. -/
theorem quaternionicResidualOrdinaryStandardModule_finrank
    (lam : Fin s → ℕ) (x : Fin s → ℝ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V) :
    letI := c
    letI : TauCeti.Comodule ℂ B V := Corestrict (N).parabolicData.compact.coordinate.toCoalgHom
    let S := quaternionicResidualOrdinaryStandardModule s m lam x
    let Z := quaternionicResidualOrdinarySymmetricCoefficient s m lam
    letI := S.coaction
    letI := Z.coaction
    Module.finrank ℂ (Hom ℂ A V S.V) = Module.finrank ℂ (Hom ℂ B V Z.V) :=
  (N).parameterEvaluation_finrank (P).preservesBracket
    (quaternionicResidualOrdinaryStandardParameters s m lam x)
    (quaternionicResidualOrdinaryStandardParameters_value s m lam x)
    (quaternionicResidualOrdinarySymmetricCoefficient s m lam) c
    (quaternionicResidualOrdinaryParameterEvaluation_bijective s m d
      (quaternionicResidualOrdinaryStandardParameters s m lam x)
      (quaternionicResidualOrdinarySymmetricCoefficient s m lam) c)

end ClassicalFPP.SectionFive
