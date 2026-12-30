import AlgebraicFPP.Symplectic.QuaternionicEvaluationTarget
import AlgebraicFPP.Symplectic.PositiveLanglandsStage
import AlgebraicFPP.Symplectic.QuaternionicCoarseData
import AlgebraicFPP.Symplectic.OppositeIntegral
import ClassicalFPP.SectionFiveQuaternionicRankOneRestriction
import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.ProductCompactPoints
import ClassicalFPP.CompactRealPoints
import ClassicalFPP.SectionThreeAlgebraicTemperedSelection
import ClassicalFPP.SectionFiveQuaternionicCompactWeightData

/-! Cited normalized Knapp--Stein theory for the original quaternionic modules.

External reference: Knapp--Stein, Intertwining Operators for Semisimple
Groups II, Theorem6.6, Proposition7.5, Lemmas8.1 and8.3, Theorem8.4,
and Proposition8.5(v) at zero parameter. The finite inducing coefficients
are the original symmetric quaternionic line coefficients with their
compensating reduced-norm parameters. The forward normalization is chosen
regular in the positive direction; regularity at zero is the unitary
regularity in Proposition8.5(v).
See https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf

The positive-image assertion on each irreducible direct summand uses
the Langlands classification and retention of lowest compact types
(Adams--van Leeuwen--Trapa--Vogan, Theorem 6.1 and Proposition 6.6(2)).
The irreducible summand is taken in the actual zero induction before
inducing in stages. See https://math.mit.edu/~dav/hermitianFormsSMFrefC.pdf

The assertion about the selected constituent in different chambers
follows by factoring the long operator through each chamber and using
multiplicity one for the prescribed lowest compact type.
-/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open AlgebraicGeometry Scheme Langlands.AlgebraicGeometry ClassicalFPP.RationalComodule
open CategoryTheory CategoryTheory.Limits
open ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData quaternionicLieCentralizerHopfIdeal
  TauCeti.GeneralLinear.coordinateHopfAlgebra
  quaternionicResidualOrdinarySymmetricCoefficient OrdinaryInduction.NormalizedData.parameterFunctor

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance chamberFibreAddGroup (lam : Fin s → ℕ) :
    AddCommGroup (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "K[" r "]" => points ℝ (Spec (CommRingCat.of R[r])) ℝ
local notation "κ" => productPointHom R[s + m] R[s]
  (CompactRealPoints.pointHom R[s + m]) (CompactRealPoints.pointHom R[s])
local notation "Std" lam:max x:max => quaternionicResidualOrdinaryStandardModule s m lam x
local notation "L[" c "]" => quaternionicResidualOrdinaryLevi s m c
local notation "Lp[" c "]" => quaternionicResidualOrdinaryLeviPair s m c
local notation "N[" c "]" => quaternionicResidualOrdinaryNormalizedData s m c
local notation "d₀" => quaternionicResidualRegularParameters s
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s

private local instance (c : Fin s → ℝ) :
    CommRing (quaternionicResidualOrdinaryCompactCoordinates s m c) := inferInstance
private local instance (c : Fin s → ℝ) :
    Algebra ℂ (quaternionicResidualOrdinaryCompactCoordinates s m c) := inferInstance
private local instance (c : Fin s → ℝ) :
    Module ℂ (quaternionicResidualOrdinaryCompactCoordinates s m c) := Algebra.toModule
private local instance (c : Fin s → ℝ) :
    HopfAlgebra ℂ (quaternionicResidualOrdinaryCompactCoordinates s m c) := inferInstance
private local instance (c : Fin s → ℝ) : (quaternionicResidualOrdinaryLeviPair s m c).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m c

/-- The chamber with all split signs reversed. -/
def quaternionicOppositeChamber (a : QuaternionicOrdinaryChamber s) :
    QuaternionicOrdinaryChamber s := (a.1, fun i ↦ -a.2 i)

/-- The standard duality of normalized induction at opposite real
parameters. This is a pairing between the original ordinary modules,
not a form on an irreducible constituent. -/
abbrev QuaternionicOrdinaryOppositePairing (lam : Fin s → ℕ) (x : Fin s → ℝ) :=
  OrdinaryKnappSteinOppositePairing
    (A := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
    (g₀ := quaternionicSymplecticRealLie ε) (P).pairCoordinates κ (Std lam x) (Std lam (-x))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The positive-image assertion on an irreducible direct summand of
the actual zero-parameter induction. The isomorphism for induction in
stages is required to preserve the inducing evaluation. -/
def QuaternionicPositiveLanglandsInput {Λ : Type*} (lam : Fin s → ℕ)
    (x : Λ → Fin s → ℝ)
    (F : AlgebraicKnappSteinFamily (quaternionicChamberStandardFamily s m lam x)) : Prop :=
  ∀ v a,
    let c := quaternionicChamberExponents a (x v)
    let degrees := quaternionicChamberDegrees a lam
    (∀ i, 0 ≤ c i) → Monotone c →
    ∀ stage : QuaternionicOrdinaryCoarseStage s m c,
      OrdinaryKnappSteinCoarseStage.Positive
        (A₀ := quaternionicCompactProductCoordinateAlgebra (s + m) s)
        (B := quaternionicResidualOrdinaryCompactCoordinates s m c)
        (C := quaternionicResidualOrdinaryCompactCoordinates s m d₀)
        (g₀ := quaternionicSymplecticRealLie ε)
        (coarse := L[c]) (fine := L[d₀])
        (E := ⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ))
        («P» := P) (Kc := Lp[c]) (Kf := Lp[d₀])
        (Nc := N[c]) (Nf := N[d₀]) stage
        (originalQuaternionicCompactWeightData (s + m) s)
        (quaternionicResidualOrdinaryNormalizedCoefficient s m degrees 0)
        (quaternionicResidualOrdinaryStandardParameters s m (0 : Fin s → ℕ) c)
        (quaternionicNormalizedChamberFibre s m lam a)
        (quaternionicChamberStandardFamily s m lam x v a)
        (quaternionicChamberStandardFamily s m lam x v (quaternionicOppositeChamber s a))
        (quaternionicFamilyEvaluation s m lam x v a)
        (F.regular v a (quaternionicOppositeChamber s a))
        (F.operator v a (quaternionicOppositeChamber s a))

/-- Rank-one restriction in Knapp--Stein II, Proposition 7.5, expressed
on the actual coefficient images. An adjacent normalized operator
preserves the kernel of restriction to the corresponding original
rank-one subgroup. This asserts neither a local transition constant nor
injectivity on a compact type. -/
def QuaternionicKnappSteinRankOneLocality {Λ : Type*} (lam : Fin s → ℕ)
    (x : Λ → Fin s → ℝ)
    (F : AlgebraicKnappSteinFamily (quaternionicChamberStandardFamily s m lam x)) : Prop :=
  (∀ v a (e : Fin 2 ↪ Fin s), (e 0).val = (e 1).val + 1 →
    ∀ h : F.regular v a (quaternionicExchangeChamber s e a),
      (quaternionicChamberCoefficientRestriction s m lam x v a
        (exchangeAmbientLieHom s m e)).ker ≤
      ((quaternionicChamberCoefficientRestriction s m lam x v
        (quaternionicExchangeChamber s e a) (exchangeAmbientLieHom s m e)).comp
          (Representations.linearMap (F.operator v a (quaternionicExchangeChamber s e a) h))).ker) ∧
  (∀ (hs : 0 < s) v a (h : F.regular v a (quaternionicFirstEndChamber s a)),
      (quaternionicChamberCoefficientRestriction s m lam x v a
        (quaternionicFirstEndInclusion s m hs)).ker ≤
      ((quaternionicChamberCoefficientRestriction s m lam x v
        (quaternionicFirstEndChamber s a) (quaternionicFirstEndInclusion s m hs)).comp
          (Representations.linearMap (F.operator v a (quaternionicFirstEndChamber s a) h))).ker)

/-- The cited general normalized Knapp--Stein theorem on the actual
ordinary modules. The regular cocycle, forward regularity, and dependence
on crossed-root parameters are recorded separately. Rank-one transition
constants and detecting-space injectivity are application results. -/
def QuaternionicStandardIntertwinersStatement.{w} : Prop :=
  ∀ (s m : ℕ)
    {Λ : Type w} (lam : Fin s → ℕ) (x : Λ → Fin s → ℝ),
    ∃ F : AlgebraicKnappSteinFamily (quaternionicChamberStandardFamily s m lam x),
      (∀ v a b,
        (∀ p q : Fin s ⊕ Fin s,
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) q →
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading b) q <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading b) p →
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (x v) p ≤
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (x v) q) →
        F.regular v a b) ∧
      F.CompactInvariantOfCrossedParameters
        (W := ⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ))
        (fun a ↦ OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a))
        (fun v ↦ OrdinaryInduction.splitDiagonalWeights (R := ℝ) (x v))
        (fun v a ↦ quaternionicFamilyEvaluation s m lam x v a) ∧
      QuaternionicPositiveLanglandsInput s m lam x F ∧
      QuaternionicKnappSteinRankOneLocality s m lam x F

end ClassicalFPP.SectionFive
