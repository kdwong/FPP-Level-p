import AlgebraicFPP.Symplectic.OrdinaryEvaluationMotion
import ClassicalFPP.SectionFiveQuaternionicNormalizedMovingTrace
import ClassicalFPP.SectionFiveQuaternionicDeformationLeviCharacter
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCoefficientInduction
import ClassicalFPP.OrdinaryInductionEvaluation
import ClassicalFPP.OrdinaryInductionAffineAction
import ClassicalFPP.OrdinaryCompactFixedFibre

/-! The normalized quaternionic parameter differential and its evaluated ambient action. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 75000
set_option maxRecDepth 768
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra
attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable {s m : ℕ} {lam : Fin s → ℕ}
local notation "d" => quaternionicResidualRegularParameters s
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "A" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m
local notation "χ" => quaternionicResidualOrdinaryStandardParameters s m lam
local notation "ψ" => quaternionicResidualOrdinaryLeviParameters s m lam
local notation "S" x => (((N).parameterFunctor (χ x) (P).preservesBracket).obj (Z lam))

private local instance : AddCommMonoid (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommMonoid
private local instance : AddCommGroup (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommGroup
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ g :=
  isKilling_complexification (L := quaternionicSymplecticRealLie ε)
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d
private local instance sourceCoordinateCommRing : CommRing A := inferInstance
private local instance sourceCoordinateAlgebra : Algebra ℂ A := inferInstance
private local instance sourceCoordinateModule : Module ℂ A := Algebra.toModule
private local instance sourceCoordinateHopf : HopfAlgebra ℂ A := inferInstance

private theorem standardParameter_pullback_apply (x : Fin s → ℝ)
    (X : (N).parabolicData.parabolic) :
    (χ x).differential X = (ψ x).differential ((N).parabolicData.projection X) := by
  exact congrArg
    (fun η : PairCharacter (N).parabolicData.parabolicPair ↦ η.differential X)
    (quaternionicResidualOrdinaryStandardParameters_eq_levi_pullback s m lam x)

namespace QuaternionicDeformationParameters

variable (D : QuaternionicDeformationParameters s m lam)

/-- The literal standard parameter, including its compact-degree
compensation, has the actual ambient moving functional as differential. -/
theorem normalizedStandardParametersAt_differential (v : ℝ)
    (X : (N).parabolicData.parabolic) :
    (χ (D.exponentsAt v)).differential X - (χ D.exponents).differential X =
      (v : ℂ) * quaternionicMovingBlockTrace m D.moving X.val := by
  exact (congrArg₂ (fun a b : ℂ ↦ a - b)
    (standardParameter_pullback_apply (D.exponentsAt v) X)
    (standardParameter_pullback_apply D.exponents X)).trans
    ((D.leviParametersAt_differential v ((N).parabolicData.projection X)).trans
      (congrArg (fun z : ℂ ↦ (v : ℂ) * z)
        (quaternionicMovingBlockTrace_normalizedProjection m D.moving X)))

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- Section 4's general compact-evaluation theorem gives the full
ambient action difference on matched original compact intertwiners.
All parabolic, compact and differential identities are established for
the actual quaternionic induction datum. -/
abbrev normalizedStandardEvaluation_action_sub
    {U : Type} [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ A U] (v : ℝ) :=
  (P).ordinary_evaluation_motion (quaternionicResidualOrdinaryLeviPair s m d) (N)
    (χ D.exponents) (χ (D.exponentsAt v)) (Z lam) (v : ℂ)
    (quaternionicMovingBlockTrace m D.moving)
    (D.normalizedStandardParametersAt_differential v)
    (quaternionicMovingBlockTrace_compact_zero m D.moving)
    (quaternionicNormalizedParabolic_compact_sum (s := s) m) (U := U)

end QuaternionicDeformationParameters
end ClassicalFPP.SectionFive
