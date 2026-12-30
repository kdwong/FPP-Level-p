import ClassicalFPP.SectionEightUnitaryLie
import ClassicalFPP.SectionEightFineCartan
import ClassicalFPP.SectionEightTranslatedSites
import ClassicalFPP.SectionEightComponentParameter
import AlgebraicFPP.OrthogonalCutTangents
import AlgebraicFPP.UnitaryFactorSelection
import AlgebraicFPP.UnitaryInducingCharacter
import ClassicalFPP.SectionFourRelativeLowestTypeCorrespondence

/-! The prescribed constituent in normalized relative unitary induction. -/
noncomputable section
open Langlands.HarishChandra Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n)
open SectionFour SectionSeven ABPTV RationalComodule

namespace StarCoordinates
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} [Q.ambientPair.Presentation] (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "Π₁" => Sites.componentSupport S a
local notation "L₀" => CompactFactor.block (StarCoordinates.phi C) (Π₁) ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "L₂" => CompactFactor.block (StarCoordinates.phi C) (Π₁)ᶜ ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "U₁" => CompactFactor.summandTangents Q (StarCoordinates.phi C) (Π₁)
local notation "U₂" => CompactFactor.summandTangents Q (StarCoordinates.phi C) (Π₁)ᶜ
local notation "A₁" => CompactFactor.coordinate (U₁)
local notation "A₂" => CompactFactor.coordinate (U₂)

/-- Identification of the first tensor factor on the connected
covering group. The compact parameter has been translated by the
common determinant differential u. -/
def SelectsComponent (Z : Representations.{0} Q.leviPair)
    (u : ℝ) (B : UnitaryBlockDatum p₀ q₀) (hB : B.IsValid) : Prop :=
  ∀ (M : GKCoordinates (ℂ ⊗[ℝ] A₁) (L₀)) [M.Presentation] (γ₁ : PairConjugation M)
    (N : GKCoordinates (ℂ ⊗[ℝ] A₂) (L₂)) [N.Presentation] (γ₂ : PairConjugation N)
    (Y : Representations.{0} M) (W : Representations.{0} N)
    (L : LeviCover (Q.leviPairConjugation V.realAdjoint) γ₁ γ₂ Z Y W),
    SectionFive.CompactRealization γ₁ → SectionFive.CompactRealization γ₂ →
    Y.IsIrreducible → Y.IsHarishChandra → W.IsIrreducible → W.IsHarishChandra →
    (∀ x y, (L.map.lie (x,y)).val = x.val + y.val) →
    (∀ t, (M.inclusion t).val = P.inclusion (coordinateTangentMap (restrict (U₁)) t)) →
    γ₁.coordinate = CoordinateConjugation.complexification (A₁) →
    (∀ X, (γ₁.lie X).val = complexificationConjugation g X.val) →
    UnitaryFactorSelection γ₁ (C.unitaryLie V S hg a ha) u B hB Y

/-- The unitary parameter correspondence on an oriented component,
with the prescribed compact type and the character on each fine
inducing block. The unitary results used here are those of Section 3
and lowest-type selection in Wong, Theorem 2.1, Proposition 4.5 and
Definition 4.7. The block labels and exponents are not supplied by
this hypothesis. -/
def UnitaryPacketRule [P.pairCoordinates.Presentation]
    (test : ∀ (F : Type) (_ : CommRing F) (_ : HopfAlgebra ℂ F)
      (Q : ProperThetaStableParabolic P F) (_ : Q.ambientPair.Presentation)
      (V : BottomLayerCartan D Q) (S : Sites (Fin n)),
      V.compactGrading = C.diagonalElement S.unitaryGrade →
      ∀ a : ℝ, 0 < a → Representations.{0} Q.leviPair → ℝ →
      ∀ B : UnitaryBlockDatum (contentLevelIndexSet S.unitaryGrade a).card
        (contentLevelIndexSet S.unitaryGrade (-a)).card, B.IsValid → Prop) : Prop :=
  ∀ {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
    {F' F : Type} [CommRing F'] [HopfAlgebra ℂ F'] [CommRing F] [HopfAlgebra ℂ F]
    {Q' : ProperThetaStableParabolic P F'} [Q'.ambientPair.Presentation]
    {Q : ProperThetaStableParabolic P F} [Q.ambientPair.Presentation]
    (U : BottomLayerCartan D Q') (V : BottomLayerCartan D Q)
    (N : NestedNormalizedParabolicData Q' Q),
    let S := Sites.ofWeight m hm hp
    let w := realCoordinateWeightMap C.basis S.signedContent
    U.compactGrading = C.diagonalElement S.signedContent →
    ∀ (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
      (T : Representations.{0} Q'.leviPair) (Z : Representations.{0} Q.leviPair)
      (φ : Module.Dual ℂ Q'.C.h) (θ : LeviCompactType F) (ξ : Module.Dual ℂ D.h),
    InLeviAdmissiblePacket U (w - Q'.rhoU.comp U.includeCompact) T →
    Q'.HasLeviInfinitesimalCharacter T φ → φ ∈ Q'.C.rootSystem.rootSpan ℝ →
    RelativePacketSubquotient N V (w - Q.rhoU.comp V.includeCompact) T Z →
    Z.IsIrreducible → Z.IsHarishChandra →
    (∃ H : Z.InvariantHermitianForm (Q.leviPairConjugation V.realAdjoint),
      H.toForm.Nondegenerate) →
    V.IsLeviLowest Z θ ξ → C.weight m = ξ + V.noncompactShift →
    ∀ (a : ℝ) (ha : 0 < a) (k : Fin n), |S.unitaryGrade k| = a →
    let u := S.rowTwist a ha k
    ∀ (B : UnitaryBlockDatum (contentLevelIndexSet S.unitaryGrade a).card
      (contentLevelIndexSet S.unitaryGrade (-a)).card) (hB : B.IsValid),
      B.lowestWeight = C.componentWeight S a ξ u →
      B.InducingCharacter u (fun j ↦ (C.fineBasis U S).dualBasis.repr φ (S.componentIndex a j)) →
      test F _ _ Q _ V S hg a ha Z u B hB

/-- Lowest-type selection for the two factors on a compatible cover. -/
def UnitaryPacketSelection [P.pairCoordinates.Presentation] : Prop :=
  C.UnitaryPacketRule (fun _ _ _ _ _ V S hg a ha Z u B hB ↦
    C.SelectsComponent V S hg a ha Z u B hB)

end StarCoordinates

end ClassicalFPP.SectionEight
