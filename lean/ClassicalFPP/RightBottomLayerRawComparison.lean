import ClassicalFPP.RightBottomLayerPairing
import ClassicalFPP.RightBottomLayerComparisonCompat

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A₀ B g₀ ι κ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{0} Q.leviPair) (hreal : P.AdjointDefinedOverReal)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  [EnoughProjectives (Representations.{0} Q.ambientPair)]
  [EnoughProjectives (Representations.{0} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{0} (Q.compactLieAtLeviGroup hC))]

local notation "BP" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket Q.degree
local notation "BK" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.degree
local notation "RP" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "RK" => zuckermanDerived (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC)
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "bD" => Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB
  (CompactHecke.localUnit S hS (Singleton.singleton j₀))
  (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
  (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)
local notation "zD" => Q.zuckermanDerived_compactLieIso hC hB
local notation "γP" => P.pairCoordinatesConjugation hreal
local notation "γQ" => Q.ambientPairConjugation hreal
local notation "ℓA" => CompactHecke.localUnit D hD (Singleton.singleton i₀)
local notation "ℓB" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "δP" => PairHecke.derivedHermitianComparisonNatIso D hD hDfin S hS hSfin
  Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket
  γP hC γQ hB ℓA
  (CompactHecke.integralAtTrivial_left D hD i₀ h₀)
  (CompactHecke.integralAtTrivial_one D hD i₀ h₀)
  ℓB (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
  (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)
  (Representations.hermitianInductionComparison Q.compactPairRestriction
    P.preservesBracket Q.ambient_preservesBracket γP hC γQ hB
    (fun _ ↦ rfl) (fun a ↦ Eq.symm (Q.compactLeviCoordinateConjugation_apply hreal a))
    (PairHecke.bernsteinCompletedAdjunction D hD hDfin S hS hSfin
      Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket)
    (PairHecke.completedRestrictionDualIso D hD hDfin S hS hSfin
      Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket hC hB))
  Q.degree
local notation "FP" => PairHecke.bernsteinDerivedFormMap D hD hDfin S hS hSfin
  Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket γP hC γQ hB
local notation "HP" => restrictedHermitianDualFunctor γP hC P.preservesBracket

local notation "γK" => P.compactLiePairConjugation hC hreal
local notation "γM" => Q.compactLieAtLeviGroupConjugation hC hreal
local notation "ηK" => Representations.hermitianInductionComparison
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) γK hC γM hB
  (fun _ ↦ rfl) (fun a ↦ Eq.symm (Q.compactLeviCoordinateConjugation_apply hreal a))
  (PairHecke.bernsteinCompletedAdjunction D hD hDfin S hS hSfin
    (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
    (Q.compactLieAtLeviGroup_preservesBracket hC))
  (PairHecke.completedRestrictionDualIso D hD hDfin S hS hSfin
    (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
    (Q.compactLieAtLeviGroup_preservesBracket hC) hC hB)
local notation "δK" => PairHecke.derivedHermitianComparisonNatIso D hD hDfin
  S hS hSfin (Q.compactLiePairRestriction hC)
  (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) γK hC γM hB ℓA
  (CompactHecke.integralAtTrivial_left D hD i₀ h₀)
  (CompactHecke.integralAtTrivial_one D hD i₀ h₀) ℓB
  (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
  (CompactHecke.integralAtTrivial_one S hS j₀ hj₀) ηK Q.degree
local notation "FK" => PairHecke.bernsteinDerivedFormMap D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) γK hC γM hB

omit [EnoughProjectives (Representations.{0} (Q.compactOppositeParabolicPair hC hB))] in
/-- The compact derived pairing equals the pairing on the actual normalized
right bottom layer, for arbitrary invariant inducing Hermitian forms. -/
theorem rawCompactPairing_eq_rightBottomLayer
    [IsIso (Q.normalizedOppositeToCoinduced Z)]
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (E₀ : BK ≅ RK)
    (hE₀ : Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀)
    (E : BP ≅ RP)
    (hE : ∀ Y : Representations.{0} Q.ambientPair,
      (ResK).map (E.hom.app Y) =
        (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ)).hom.app Y)
    (HA : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm γQ) :
    let U := Q.oppositeInducedCompactSubmodule hC Z
    let X := Q.rightCohomologicalInduction Q.degree Z
    let T : (BP).obj (Q.oppositeInducedPair (Q.normalizedLevi Z)) ≅ X :=
      E.app _ ≪≫ (RP).mapIso (asIso (Q.normalizedOppositeToCoinduced Z))
    let fL := FP E δP (HA.toDualMorphism hB Q.ambient_preservesBracket)
    let fR : X ⟶ (HP).obj (op X) := T.inv ≫ fL ≫ (HP).map T.inv.op
    let bottom := Q.rightCohomologicalInductionBottomLayerMap hC Z hB
    let f₀ := (Q.oppositeInducedCompactHermitianForm hC Z hreal HA).toDualMorphism
      hB (Q.compactLieAtLeviGroup_preservesBracket hC)
    ∀ v w : ((BK).obj U.asGK).V,
      restrictedHermitianFunctorEvaluation ((BK).obj U.asGK) γK hC
          (P.compactLiePair_preservesBracket hC)
          (linearMap (FK E₀ δK f₀) v) w =
        restrictedHermitianEvaluation X γP hC P.preservesBracket
          (linearMap fR (linearMap bottom (linearMap (E₀.hom.app U.asGK) v)))
          (linearMap bottom (linearMap (E₀.hom.app U.asGK) w)) := by
  intro U X T fL fR bottom f₀ v w
  have hcompat := Q.compactMiddleComparison_compatible
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
    φ E₀ hE₀ E hE (Q.oppositeInducedPair (Q.normalizedLevi Z))
  have hpair := Q.derivedHermitianInductionPairing_bottomLayer
    D hD hDfin S hS hSfin hC hB hreal ℓA
    (CompactHecke.integralAtTrivial_left D hD i₀ h₀)
    (CompactHecke.integralAtTrivial_one D hD i₀ h₀) ℓB
    (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
    (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)
    Z E E₀ HA hcompat v w
  have htransport := Q.rightBottomLayerHermitianTransport
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal
    φ E₀ hE₀ E hE HA v w
  exact hpair.trans htransport.symm

end ClassicalFPP.ProperThetaStableParabolic
