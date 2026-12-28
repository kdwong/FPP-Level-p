import ClassicalFPP.LieRestrictionTensor
import ClassicalFPP.ComparisonTensorLift
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCMatchedBottomLayerTensor
import AlgebraicFPP.HCMultiplicityPairing

noncomputable section

-- Omit large cochain types only from the optional library-suggestion statistics.
run_cmd Lean.modifyEnv fun env ↦
  (["comparison_compactHom_maps_isIso",
    "compactComparison_leftBottomLayer_map",
    "compactComparison_leftBottomLayer_identities",
    "exists_comparisonImage_pairing_on_leviTensor",
    "exists_selectedQuotient_leviTensorLift_of_range_le",
    "exists_bottomLayerComparison_radicalQuotient",
    "exists_selectedQuotient_pairing_on_leviTensor",
    "exists_selectedQuotient_pairing_of_shifted_highestWeight",
    "exists_selectedQuotient_calibrated_lift_of_range_le_hc",
    "exists_simultaneous_selectedQuotient_calibrated_lifts_of_generating_types_hc",
    "exists_simultaneous_selectedQuotient_calibrated_lifts_hc"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CategoryTheory Opposite Langlands.RealCoveringGroups ClassicalFPP.PairHecke
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{u} Q.leviPair) (hreal : P.AdjointDefinedOverReal)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  [pA : EnoughProjectives (Representations.{u} Q.ambientPair)]
  [pO : EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [pL : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]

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

local notation "I" => Q.oppositeInducedPair (Q.normalizedLevi Z)
local notation "W" => (BP).obj (I)
local notation "gI" => compactLieInducedGenerator Q.oppositeParabolic
  ((Q.normalizedLevi Z).action.comp Q.oppositeLeviProjection)
local notation "X" => Q.rightCohomologicalInduction Q.degree Z
local notation "bottom" => Q.rightCohomologicalInductionBottomLayerMap hC Z hB
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)

local notation "compactInclusion" => ofMap (Q.oppositeInducedCompactSubmodule hC Z).inclusion
  (Q.oppositeInducedCompactSubmodule hC Z).inclusion_intertwines
local notation "m" => (BK).map (compactInclusion) ≫ ((bD) Q.degree).inv.app (I)

section

variable (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)

local notation "QT[" T "]" => Q.CompactOppositeNilradicalCoinvariants hC hB
  (Q.compactOppositeTypeCoefficient hC hB T)
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
attribute [local instance] imageSignatureTypeFinite imageSignatureQuotientAddGroup
  imageSignatureSourceAddGroup imageSignatureQuotientCoaction imageSignatureSourceCoaction
  imageSignatureMultiplicityAddGroup
local notation "M[" T "]" => TauCeti.Comodule.Hom ℂ B (QT[T]) (U)

local notation "ev[" T "]" => evaluation (A := B) («U» := (QT[T])) (V := (U))
local notation "bS" => Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ

local notation "a[" E "]" => (E).hom.app (I) ≫ (RP).map (Q.normalizedOppositeToCoinduced Z)
local notation "sgn" => ((hermitianCohomologySign Q.degree : ℤ) : ℂ)
local notation "f[" E "," HA "]" => (sgn) • FP E δP ((HA).toDualMorphism hB Q.ambient_preservesBracket)
local notation "evW" => restrictedHermitianEvaluation (W) γP hC P.preservesBracket

set_option allowUnsafeReducibility true in
attribute [local irreducible] derivedHermitianComparisonNatIso
  bernsteinDerived_compactLieIso zuckermanDerived_compactLieIso
  bernsteinFunctor zuckermanFunctor bernsteinDerived zuckermanDerived
  bernsteinDerivedFormMap

/-- Containment of a left coefficient tensor in a fixed comparison
source yields a calibrated lift of the original full Levi isotypic
space. Its quotient pairing uses the comparison form already fixed
on the selected ambient irreducible. The same tensor lift determines the comparison
on compact multiplicity spaces whenever all copies lift. -/
theorem exists_selectedQuotient_calibrated_lift_of_range_le_hc
    {d : CompactWeightData P} (C : BottomLayerCartan d Q)
    {Y : Langlands.HarishChandra.HC.{u} ρX.pair}
    (F : ABPTV.BottomLayerSubquotient Q Z Y)
    {G : Representations.{u} P.pairCoordinates} (k : G ⟶ (W)) (c : G ⟶ F.source)
    (H : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX Y).InvariantHermitianForm γP)
    (HA : (I).InvariantHermitianForm γQ)
    (E₀ : BK ≅ RK)
    (hE₀ : Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀)
    (E : BP ≅ RP)
    (hmatch : ∀ Y : Representations.{u} Q.ambientPair,
      (ResK).map (E.hom.app Y) =
        (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ)).hom.app Y)
    (hZ : bZ.toForm.Nondegenerate)
    (hk : Function.Injective (linearMap k)) (hc : k ≫ (a[E]) = c ≫ F.inclusion)
    (hH : ∀ v w : G.V,
      conj (evW (linearMap (f[E, HA]) (linearMap k v)) (linearMap k w)) =
        evW (linearMap (f[E, HA]) (linearMap k w)) (linearMap k v) →
      H.toForm (linearMap (c ≫ F.quotient) v) (linearMap (c ≫ F.quotient) w) =
        evW (linearMap (f[E, HA]) (linearMap k w)) (linearMap k v))
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (δ : CompactType A₀) (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift))
    (bT : (P.compactTypePairLift hC δ).InvariantHermitianForm
      (P.compactLiePairConjugation hC hreal))
    (hp : ∀ t : (P.compactTypePairLift hC δ).V, t ≠ 0 → 0 < (bT.toForm t t).re) :
    let T := P.compactTypePairLift hC δ
    let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
    letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
    Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E₀ bT hp →
    LinearMap.range ((linearMap m).comp (Q.compactBottomLayerLeviTensorLift
      D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hp)) ≤
        LinearMap.range (linearMap k) →
    (∃ j : τ.isotypic Z.coaction →ₗ[ℂ] F.source.V,
      (∀ v, linearMap F.inclusion (j v) ∈ LinearMap.range (linearMap (bottom))) ∧
      (∀ v, linearMap F.quotient (j v) ∈ δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX Y).coaction) ∧
      ∀ v w, H.toForm (linearMap F.quotient (j v)) (linearMap F.quotient (j w)) =
        bZ.toForm (v : Z.V) (w : Z.V)) ∧
      Q.HasSelectedMultiplicityComparison hC hB Z hreal bZ F H τ δ := by
  intro T e
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  refine fun hpair hcast ↦ ?_
  have hT := P.compactTypePairLift_irreducible hC δ
  have hchosenHighest := P.compactTypePairLift_highest hC d δ _ hδ
  obtain ⟨v, hv, hcart, hpos⟩ := hchosenHighest
  have hquotientLift := Q.exists_selectedQuotient_leviTensorLift_of_range_le
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ φ k c F.inclusion F.quotient H
    C.ambientConnected HA E₀ hE₀ E hmatch T hT bT hp hpair hZ hk hc hcast hH
  obtain ⟨j, _, hj, hform⟩ := hquotientLift
  let l := Q.rightBottomLayerLeviTensorLift D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hp E₀
  have hjB (x) : linearMap F.inclusion (j x) ∈ LinearMap.range (linearMap (bottom)) := by
    exact ⟨_, (hj x).symm⟩
  have hrange := Q.rightBottomLayerLeviTensorLift_range_le_isotypic
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hp E₀
  have he := restrictLieFunctor_coaction (P := P.pairCoordinates) (Q := P.compactLiePair hC)
    P.k.incl (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC) (X)
  have hi := (C.compactLift_homTensorEvaluation_range δ ((ResK).obj (X))).trans
    (congrArg (fun b : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) (X).V ↦ δ.isotypic b) he)
  have hiso (x) : linearMap F.inclusion (j x) ∈ δ.isotypic (X).coaction :=
    hi.le (hrange ⟨x, (hj x).symm⟩)
  constructor
  · have result := C.exists_calibrated_inducingLift_of_tensorLift_hc
      Z T F C.ambient_isLinearlyReductive H φ bZ τ ξ hτ δ hT v hv hcart hpos bT hp j hjB hiso hform
    exact result
  exact Q.selectedMultiplicityComparison_of_tensorLift
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ φ F H C E₀ τ ξ hτ δ hδ bT hp
    j hj hform

end
end ClassicalFPP.ProperThetaStableParabolic
