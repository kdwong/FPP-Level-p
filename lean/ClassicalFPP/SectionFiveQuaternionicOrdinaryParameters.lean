import ClassicalFPP.SectionFiveQuaternionicOrdinaryFibreTrace
import ClassicalFPP.SectionFiveQuaternionicOrdinaryProjection
import ClassicalFPP.PairCharacterPullbackSum
import ClassicalFPP.OrdinaryHalfDensityFromTrace

/-! The actual continuous split characters for the residual quaternionic ordinary parabolic. -/

noncomputable section
open LieAlgebra ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

universe u

attribute [local instance] LieRing.ofAssociativeRing

private def determinantTraceParameter
    {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    {P : AlgebraicPair B g} (X : PairModule P) [FiniteDimensional ℂ X.V]
    (hzero : ∀ D, PairModule.actionTrace X (P.inclusion D) = 0) (z : ℂ) : PairCharacter P := by
  let χ := pairDeterminantCharacter X 1
  have hd : χ.differential.toLinearMap = PairModule.actionTrace X := by
    apply LinearMap.ext
    intro y
    simp only [χ, pairDeterminantCharacter, Nat.cast_one, one_smul]
    rfl
  exact OrdinaryInduction.trivialCompactScale P χ
    (fun D ↦ (LinearMap.congr_fun hd (P.inclusion D)).trans (hzero D)) z

private theorem determinantTraceParameter_differential
    {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    {P : AlgebraicPair B g} (X : PairModule P) [FiniteDimensional ℂ X.V]
    (hzero : ∀ D, PairModule.actionTrace X (P.inclusion D) = 0) (z : ℂ) (x : g) :
    (determinantTraceParameter X hzero z).differential x = z * PairModule.actionTrace X x := by
  simp only [determinantTraceParameter, OrdinaryInduction.trivialCompactScale,
    pairDeterminantCharacter, Nat.cast_one, one_smul]
  rfl

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "Q" => quaternionicResidualOrdinaryParabolicPair s m d
local notation "π" => quaternionicResidualOrdinaryLeviProjection s m d

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

/-- The continuous determinant character on one actual quaternionic line,
with prescribed real exponent and trivial full compact character. -/
def quaternionicResidualOrdinaryLineParameter (i : Fin s) (x : ℝ) : PairCharacter M :=
  determinantTraceParameter (quaternionicResidualOrdinaryFibreDefiningModule s m d (d i))
    (quaternionicResidualRegularFibreTrace_compact_zero s m i) (x : ℂ)

theorem quaternionicResidualOrdinaryLineParameter_value (i : Fin s) (x : ℝ) :
    (quaternionicResidualOrdinaryLineParameter s m i x).value = 1 := rfl

theorem quaternionicResidualOrdinaryLineParameter_differential (i : Fin s) (x : ℝ) (X : L) :
    (quaternionicResidualOrdinaryLineParameter s m i x).differential X =
      (x : ℂ) * quaternionicResidualRegularFibreTrace s m i X :=
  determinantTraceParameter_differential
    (quaternionicResidualOrdinaryFibreDefiningModule s m d (d i))
    (quaternionicResidualRegularFibreTrace_compact_zero s m i) (x : ℂ) X

/-- The line character pulled back to the actual ordinary parabolic. -/
def quaternionicResidualOrdinaryParabolicLineParameter (i : Fin s) (x : ℝ) : PairCharacter Q :=
  (quaternionicResidualOrdinaryLineParameter s m i x).pullbackAlong π
    (quaternionicResidualOrdinaryLeviProjection_inclusion s m d)
    (quaternionicResidualOrdinaryLeviProjection_adjoint s m d)

theorem quaternionicResidualOrdinaryParabolicLineParameter_differential
    (i : Fin s) (x : ℝ) (X : quaternionicResidualOrdinaryParabolic s m d) :
    (quaternionicResidualOrdinaryParabolicLineParameter s m i x).differential X =
      (x : ℂ) * quaternionicResidualRegularFibreTrace s m i ((π) X) :=
  quaternionicResidualOrdinaryLineParameter_differential s m i x ((π) X)

/-- The simultaneous continuous inducing character, including the empty
family of quaternionic lines in rank zero. -/
def quaternionicResidualOrdinaryParameters (x : Fin s → ℝ) : PairCharacter Q :=
  PairCharacter.finiteTrivialSum (fun i ↦ quaternionicResidualOrdinaryParabolicLineParameter s m i (x i))
    (fun _ ↦ rfl)

theorem quaternionicResidualOrdinaryParameters_value (x : Fin s → ℝ) :
    (quaternionicResidualOrdinaryParameters s m x).value = 1 := rfl

theorem quaternionicResidualOrdinaryParameters_differential (x : Fin s → ℝ)
    (X : quaternionicResidualOrdinaryParabolic s m d) :
    (quaternionicResidualOrdinaryParameters s m x).differential X =
      ∑ i, (x i : ℂ) * quaternionicResidualRegularFibreTrace s m i ((π) X) := by
  change (∑ i, (quaternionicResidualOrdinaryParabolicLineParameter s m i (x i)).differential.toLinearMap) X = _
  simp only [LinearMap.sum_apply, LieHom.coe_toLinearMap,
    quaternionicResidualOrdinaryParabolicLineParameter_differential]

end ClassicalFPP.SectionFive
