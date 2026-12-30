import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRestrictedAdjacent
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRadicalAction
import ClassicalFPP.SectionFiveExchangeUpperParabolic

/-! The normalized coefficient on the upper exchange parabolic. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 120000
set_option diagnostics true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

private abbrev pullbackFibreAction {B q u : Type}
    [CommRing B] [HopfAlgebra ℂ B] [LieRing q] [LieAlgebra ℂ q]
    [LieRing u] [LieAlgebra ℂ u] {Q : GKCoordinates B q} [Q.Presentation]
    (Y : Representations.{0} Q) (i : u →ₗ⁅ℂ⁆ q) :=
  Y.action.comp i

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "χ" lam:max x:max => quaternionicResidualOrdinaryStandardParameters s m lam x

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ g := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

variable (ι : exchangeUpperParabolic →ₗ⁅ℂ⁆
  (quaternionicResidualOrdinaryNormalizedData s m (quaternionicResidualRegularParameters s)).parabolicData.parabolic)

/-- Pullback of the original half-density and character twist. -/
abbrev exchangeUpperFibre (lam : Weight s) (x : Fin s → ℝ) :=
  pullbackFibreAction (pairCharacterTwist (χ lam x) ((N).inflationFunctor.obj (Z lam))) ι

/-- The split scalar is evaluated on the original coefficient before the pullback. -/
theorem exchangeUpperFibre_split
    (lam : Weight s) (x : Fin s → ℝ) (i j : Fin s) (hij : j.val = i.val + 1)
    (z : (Z lam).V)
    (h : ι exchangeUpperSplit = quaternionicResidualOrdinarySplitParabolicElement s m
      (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ))) :
    exchangeUpperFibre s m ι lam x exchangeUpperSplit z =
      (2 * ((x j : ℂ) - (x i : ℂ) + 2)) • z :=
  quaternionicResidualOrdinaryNormalizedFibre_restricted_adjacent s m
    (u := exchangeUpperParabolic) ι exchangeUpperSplit lam x i j hij z h

theorem exchangeUpperFibre_nil
    (lam : Weight s) (x : Fin s → ℝ) (Y : exchangeUpperNilradical) (z : (Z lam).V)
    (h : (ι (LieSubalgebra.inclusion exchangeUpperNilradical_le Y)).val ∈
      quaternionicResidualOrdinaryRadical s m d) :
    exchangeUpperFibre s m ι lam x (LieSubalgebra.inclusion exchangeUpperNilradical_le Y) z = 0 :=
  quaternionicResidualOrdinaryNormalizedFibre_radical_zero s m d (Z lam) (χ lam x)
    (ι (LieSubalgebra.inclusion exchangeUpperNilradical_le Y)) h z

end ClassicalFPP.SectionFive
