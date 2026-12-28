import ClassicalFPP.ComparisonBottomLayerMap
import ClassicalFPP.CompactBottomLayerSignature
import ClassicalFPP.RationalCompactCompleteReducibility
import ClassicalFPP.RightBottomLayerTensorLift
import ClassicalFPP.NormalizedLeftDerivedHermitianRadical
import ClassicalFPP.RightBottomLayerMultiplicity
import ClassicalFPP.SelectedQuotientPairing
import ClassicalFPP.CompactBottomLayerTensorNondegenerate
import ClassicalFPP.MatchedBottomLayerTensor
import ClassicalFPP.CompactReferenceForms
import ClassicalFPP.CohomologicalBottomLayerPairing

noncomputable section

-- Omit large cochain types only from the optional library-suggestion statistics.
run_cmd Lean.modifyEnv fun env ↦
  (["compactComparison_leftBottomLayer_identities",
    "exists_comparisonImage_pairing_on_leviTensor",
    "exists_selectedQuotient_leviTensorLift_of_range_le",
    "exists_bottomLayerComparison_radicalQuotient",
    "exists_selectedQuotient_pairing_on_leviTensor",
    "exists_selectedQuotient_pairing_of_shifted_highestWeight",
    "exists_selectedQuotient_calibrated_lift_of_range_le",
    "exists_simultaneous_selectedQuotient_calibrated_lifts_of_generating_types",
    "exists_simultaneous_selectedQuotient_calibrated_lifts"] : List String).foldl (fun env name ↦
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

private theorem conjugate_rank_ratio_pairing {m n : ℕ} {x y p q : ℂ}
    (hx : x = ((m : ℂ) / (n : ℂ)) * p)
    (hy : y = ((m : ℂ) / (n : ℂ)) * q) (hpq : conj p = q) :
    conj x = y := by
  rw [hx, hy, map_mul, map_div₀, map_natCast, map_natCast, hpq]

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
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
local instance imageSignatureTypeFinite (T : Representations.{u} (P.compactLiePair hC))
    [FiniteDimensional ℂ T.V] :
    FiniteDimensional ℂ (Q.compactOppositeTypeCoefficient hC hB T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance imageSignatureQuotientAddGroup (T : Representations.{u} (P.compactLiePair hC)) : AddCommGroup (QT[T]) := Submodule.Quotient.addCommGroup _
local instance imageSignatureSourceAddGroup : AddCommGroup (U) := TensorProduct.addCommGroup
local instance imageSignatureQuotientCoaction (T : Representations.{u} (P.compactLiePair hC)) : TauCeti.Comodule ℂ B (QT[T]) :=
  Q.compactOppositeNilradicalCoinvariantCoaction hC hB
    (Q.compactOppositeTypeCoefficient hC hB T)
local instance imageSignatureSourceCoaction : TauCeti.Comodule ℂ B (U) :=
  Q.compactOppositeDeterminantLeviCoaction hC hB Z
local notation "M[" T "]" => TauCeti.Comodule.Hom ℂ B (QT[T]) (U)
local instance imageSignatureMultiplicityAddGroup (T : Representations.{u} (P.compactLiePair hC)) : AddCommGroup (M[T]) :=
  Module.addCommMonoidToAddCommGroup ℂ

local notation "ev[" T "]" => evaluation (A := B) («U» := (QT[T])) (V := (U))
local notation "bS" => Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ

local notation "a[" E "]" => (E).hom.app (I) ≫ (RP).map (Q.normalizedOppositeToCoinduced Z)
local notation "sgn" => ((hermitianCohomologySign Q.degree : ℤ) : ℂ)
local notation "f[" E "," HA "]" => (sgn) • FP E δP ((HA).toDualMorphism hB Q.ambient_preservesBracket)
local notation "evW" => restrictedHermitianEvaluation (W) γP hC P.preservesBracket

/-- The fixed compact and ambient comparisons determine the right bottom-layer
map and the signed pairing on its lifts to left induction. -/
theorem compactComparison_leftBottomLayer_identities
    (HA : (I).InvariantHermitianForm γQ)
    (E₀ : BK ≅ RK)
    (hE₀ : Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀)
    (E : BP ≅ RP)
    (hmatch : ∀ Y : Representations.{u} Q.ambientPair,
      (ResK).map (E.hom.app Y) =
        (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ)).hom.app Y)
    :
    (E₀.hom.app (UM) ≫ bottom = m ≫ (ResK).map (a[E])) ∧
      ∀ v w : ((BK).obj (UM)).V,
        evW (linearMap (f[E, HA]) (linearMap m w)) (linearMap m v) =
          Q.compactBottomLayerSignedDerivedForm D hD hDfin S hS hSfin
            hC hB i₀ h₀ j₀ hj₀ Z hreal HA E₀ v w := by
  let a := a[E]
  let f := f[E, HA]
  have hrest := Q.bernsteinZuckermanMiddle_compactCoefficient_restriction
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
    (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀ hE₀ (I)
  have hcomm : (ResK).map (E.hom.app (I)) ≫ ((zD) Q.degree).hom.app (I) =
      ((bD) Q.degree).hom.app (I) ≫ E₀.hom.app ((ResM).obj (I)) := by
    exact (congrArg (· ≫ ((zD) Q.degree).hom.app (I)) (hmatch (I))).trans hrest.symm
  have hmap : E₀.hom.app (UM) ≫ bottom = m ≫ (ResK).map a :=
    Q.compactComparison_leftBottomLayer_map D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
      Z φ E₀ hE₀ E hmatch
  have hraw (v w : ((BK).obj (UM)).V) :
      evW (linearMap f (linearMap m w)) (linearMap m v) =
        Q.compactBottomLayerSignedDerivedForm D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ Z hreal HA E₀ v w := by
    have he := Q.derivedHermitianInductionPairing_bottomLayer D hD hDfin S hS hSfin
      hC hB hreal ℓA
      (CompactHecke.integralAtTrivial_left D hD i₀ h₀)
      (CompactHecke.integralAtTrivial_one D hD i₀ h₀) ℓB
      (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
      (CompactHecke.integralAtTrivial_one S hS j₀ hj₀) Z E E₀ HA hcomm w v
    let F := (FP) E (δP) (HA.toDualMorphism hB Q.ambient_preservesBracket)
    have hsign := LinearMap.congr_fun
      ((evW).map_smul (sgn) (linearMap F (linearMap m w))) (linearMap m v)
    exact hsign.trans (congrArg (fun z : ℂ ↦ (sgn) • z) he.symm)
  exact ⟨hmap, hraw⟩

include D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ pA pO pL in
/-- In the image of the parabolic comparison, one invariant Hermitian
form computes the coefficient pairing on all compact bottom-layer
tensors. The comparison need only be injective on the multiplicities
of a family of compact generators. -/
theorem exists_comparisonImage_pairing_on_leviTensor
    (hconn : ∀ a : ℂ ⊗[ℝ] A₀, a * a = a → a = 0 ∨ a = 1)
    (hred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀))
    (HA : (I).InvariantHermitianForm γQ)
    (hc : ∀ (v : Z.V) (x : (I).V),
      HA.toForm (gI v) x = bZ.toForm v (Q.comparisonCounit (Q.normalizedLevi Z) x))
    (E₀ : BK ≅ RK)
    (hE₀ : Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀)
    (E : BP ≅ RP)
    (hmatch : ∀ Y : Representations.{u} Q.ambientPair,
      (ResK).map (E.hom.app Y) =
        (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ)).hom.app Y)
    (hpair : ∀ (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
      (hT : T.IsIrreducible) (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
      (hnd : bT.toForm.Nondegenerate)
      (hp : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re),
      Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
        i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E₀ bT hp) :
    let a := E.hom.app (I) ≫ (RP).map (Q.normalizedOppositeToCoinduced Z)
    P.ComparisonGeneratedByCompactTypes hreal hC a →
      ∃ H : (intertwinerImage a).InvariantHermitianForm γP,
        ∀ (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
          (hT : T.IsIrreducible) (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
          (hp : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re),
          ∃ j : (M[T]) ⊗[ℂ] (QT[T]) →ₗ[ℂ] (intertwinerImage a).V,
            (∀ x, (stableImage (morphism_intertwines a)).inclusion (j x) =
              Q.rightBottomLayerLeviTensorLift D hD hDfin S hS hSfin
                hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hp E₀ x) ∧
            ∀ x y, H.toForm (j x) (j y) =
              ((Module.finrank ℂ (QT[T]) : ℂ) / (Module.finrank ℂ T.V : ℂ)) *
                (bS) ((ev[T]) x) ((ev[T]) y) := by
  intro a hgen
  let s : ℂ := ((hermitianCohomologySign Q.degree : ℤ) : ℂ)
  let f := s • FP E δP (HA.toDualMorphism hB Q.ambient_preservesBracket)
  have himageForm := Q.exists_normalizedLeftDerivedImageForm_of_compactGenerators
    hreal hC hB Z Q.degree bZ HA hc (W) (E.app (I)) ((δP).app (op (I))) hred s hgen
  obtain ⟨H, hH⟩ := himageForm
  have hidentities := Q.compactComparison_leftBottomLayer_identities
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal φ HA E₀ hE₀ E hmatch
  obtain ⟨hmap, hraw⟩ := hidentities
  refine ⟨H, ?_⟩
  intro T _ hT bT hp
  let l := Q.compactBottomLayerLeviTensorLift D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hp
  let k := (linearMap m).comp l
  let j := (linearMap (intertwinerToImage a)).comp k
  refine ⟨j, ?_, ?_⟩
  · intro x
    change linearMap a (linearMap m (l x)) = _
    exact (LinearMap.congr_fun (congrArg linearMap hmap) (l x)).symm
  · have hcomp (x y : M[T] ⊗[ℂ] (QT[T])) :
        evW (linearMap f (k y)) (k x) =
          ((Module.finrank ℂ (QT[T]) : ℂ) / (Module.finrank ℂ T.V : ℂ)) *
            (bS) ((ev[T]) x) ((ev[T]) y) :=
      (hraw (l x) (l y)).trans
        (Q.compactBottomLayer_pairing_on_leviTensor D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA bT hp E₀ hconn hT
          (hpair T hT bT (nondegenerate_of_diagonal_positive bT.toForm hp) hp) x y)
    intro x y
    refine (hH (k x) (k y) ?_).trans (hcomp x y)
    change conj (evW (linearMap f (k x)) (k y)) = evW (linearMap f (k y)) (k x)
    exact conjugate_rank_ratio_pairing (hcomp y x) (hcomp x y)
      ((Q.compactBottomLayerCoefficientSourceForm_symm hC hB hreal Z φ bZ).eq
        ((ev[T]) y) ((ev[T]) x))

/-- Every bottom-layer lift contained in the chosen source inherits the
same form on the selected quotient. Nondegeneracy of the coefficient
pairing proves injectivity after passage to the quotient. -/
theorem exists_selectedQuotient_leviTensorLift_of_range_le
    {G S₁ Y : Representations.{u} P.pairCoordinates}
    (k : G ⟶ (W)) (c : G ⟶ S₁) (i₁ : S₁ ⟶ (X)) (q₁ : S₁ ⟶ Y)
    (H : Y.InvariantHermitianForm γP)
    (hconn : ∀ a : ℂ ⊗[ℝ] A₀, a * a = a → a = 0 ∨ a = 1)
    (HA : (I).InvariantHermitianForm γQ)
    (E₀ : BK ≅ RK)
    (hE₀ : Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀)
    (E : BP ≅ RP)
    (hmatch : ∀ Y : Representations.{u} Q.ambientPair,
      (ResK).map (E.hom.app Y) =
        (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ)).hom.app Y)
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
    (hp : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (hpair : Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E₀ bT hp)
    (hZ : bZ.toForm.Nondegenerate)
    (hk : Function.Injective (linearMap k)) (hc : k ≫ (a[E]) = c ≫ i₁)
    (hcast : LinearMap.range ((linearMap m).comp (Q.compactBottomLayerLeviTensorLift
      D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hp)) ≤
        LinearMap.range (linearMap k))
    (hH : ∀ v w : G.V,
      conj (evW (linearMap (f[E, HA]) (linearMap k v)) (linearMap k w)) =
        evW (linearMap (f[E, HA]) (linearMap k w)) (linearMap k v) →
      H.toForm (linearMap (c ≫ q₁) v) (linearMap (c ≫ q₁) w) =
        evW (linearMap (f[E, HA]) (linearMap k w)) (linearMap k v)) :
    ∃ j : (M[T]) ⊗[ℂ] (QT[T]) →ₗ[ℂ] S₁.V,
        Function.Injective ((linearMap q₁).comp j) ∧
        (∀ x, linearMap i₁ (j x) =
          Q.rightBottomLayerLeviTensorLift D hD hDfin S hS hSfin hC hB
            i₀ h₀ j₀ hj₀ Z T hreal bT hp E₀ x) ∧
        ∀ x y, H.toForm (linearMap q₁ (j x)) (linearMap q₁ (j y)) =
          ((Module.finrank ℂ (QT[T]) : ℂ) / (Module.finrank ℂ T.V : ℂ)) *
            (bS) ((ev[T]) x) ((ev[T]) y) := by
  let f := f[E, HA]
  let a := a[E]
  have hidentities := Q.compactComparison_leftBottomLayer_identities
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal φ HA E₀ hE₀ E hmatch
  obtain ⟨hmap, hraw⟩ := hidentities
  let l := Q.compactBottomLayerLeviTensorLift D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hp
  let F := (linearMap m).comp l
  let e := LinearEquiv.ofInjective (linearMap k) hk
  let lG := e.symm.toLinearMap.comp (F.codRestrict _ (fun x ↦ hcast ⟨x, rfl⟩))
  have hF (x : (M[T]) ⊗[ℂ] (QT[T])) : linearMap k (lG x) = F x :=
    congrArg Subtype.val (e.apply_symm_apply _)
  let j := (linearMap c).comp lG
  let r : ℂ := (Module.finrank ℂ (QT[T]) : ℂ) / (Module.finrank ℂ T.V : ℂ)
  have hcomp (x y : (M[T]) ⊗[ℂ] (QT[T])) :
      evW (linearMap f (F y)) (F x) = r * (bS) ((ev[T]) x) ((ev[T]) y) :=
    (hraw (l x) (l y)).trans
      (Q.compactBottomLayer_pairing_on_leviTensor D hD hDfin S hS hSfin
        hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA bT hp E₀ hconn hT hpair x y)
  have hform (x y : (M[T]) ⊗[ℂ] (QT[T])) :
      H.toForm (linearMap q₁ (j x)) (linearMap q₁ (j y)) =
        r * (bS) ((ev[T]) x) ((ev[T]) y) := by
    have hbefore (u v : (M[T]) ⊗[ℂ] (QT[T])) :
        evW (linearMap f (linearMap k (lG v))) (linearMap k (lG u)) =
          r * (bS) ((ev[T]) u) ((ev[T]) v) :=
      (congrArg₂ (fun a b : (W).V ↦ evW (linearMap f b) a) (hF u) (hF v)).trans
        (hcomp u v)
    exact (hH (lG x) (lG y) (conjugate_rank_ratio_pairing
      (hbefore y x) (hbefore x y)
      ((Q.compactBottomLayerCoefficientSourceForm_symm hC hB hreal Z φ bZ).eq
        ((ev[T]) y) ((ev[T]) x)))).trans (hbefore x y)
  have hnondeg := Q.compactBottomLayerCoefficientTensor_nondegenerate S hS hC hB j₀ hj₀
    Z T hreal φ bZ bT hp hconn hT hZ
  have hsimple := Q.compactType_nilradicalCoinvariants_simple_of_connected hC hB T hconn
    hT hreal bT hp
  letI : Nontrivial (QT[T]) := hsimple.1
  letI : Nontrivial T.V := hT.1
  have hr : r ≠ 0 := div_ne_zero
    (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) («M» := (QT[T]))).ne')
    (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) («M» := T.V)).ne')
  have hj : Function.Injective ((linearMap q₁).comp j) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply hnondeg.1 x
    intro y
    have hz := hform x y
    change linearMap q₁ (j x) = 0 at hx
    have hz₀ := LinearMap.congr_fun
      ((congrArg H.toForm hx).trans (map_zero H.toForm)) (linearMap q₁ (j y))
    exact (mul_eq_zero.mp (hz.symm.trans hz₀)).resolve_left hr
  refine ⟨j, hj, ?_, hform⟩
  intro x
  have hleft : linearMap i₁ (j x) = linearMap a (linearMap k (lG x)) :=
    (LinearMap.congr_fun (congrArg linearMap hc) (lG x)).symm
  exact hleft.trans ((congrArg (linearMap a) (hF x)).trans
    (LinearMap.congr_fun (congrArg linearMap hmap) (l x)).symm)

/-- A Levi tensor transported to ambient induction lies in the isotypic
subspace for its compact type. -/
theorem compactBottomLayer_mappedLeviTensor_range_le
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
    (hp : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re) :
    LinearMap.range ((linearMap m).comp (Q.compactBottomLayerLeviTensorLift
      D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hp)) ≤
        LinearMap.range (homTensorEvaluation T ((ResK).obj (W))) := by
  let l := Q.compactBottomLayerLeviTensorLift D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hp
  rintro _ ⟨y, rfl⟩
  have hly : l y ∈ LinearMap.range (homTensorEvaluation T ((BK).obj (UM))) := by
    exact (Q.compactBottomLayerLeviTensorEvaluation_range D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Z T).le ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := hly
  change linearMap m (l y) ∈ LinearMap.range (homTensorEvaluation T ((ResK).obj (W)))
  exact homTensorEvaluation_mem_of_image T (m) hz

end
end ClassicalFPP.ProperThetaStableParabolic
