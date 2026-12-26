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
  (["comparison_compactHom_maps_isIso",
    "compactComparison_leftBottomLayer_map",
    "compactComparison_leftBottomLayer_identities",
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
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

private theorem homTensorEvaluation_mem_of_image {A g : Type*}
    [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g] {P : PairCoordinates A g}
    (T : GKModule.{u} P) {X Y : GKModule.{u} P} (a : X ⟶ Y)
    {z : (T ⟶ X) ⊗[ℂ] T.V} {x : X.V} (hz : homTensorEvaluation T X z = x) :
    linearMap a x ∈ LinearMap.range (homTensorEvaluation T Y) := by
  subst x
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add z z' hz hz' => simpa only [map_add] using Submodule.add_mem _ hz hz'
  | tmul g t => exact ⟨(g ≫ a) ⊗ₜ[ℂ] t, rfl⟩

private theorem conjugate_rank_ratio_pairing {m n : ℕ} {x y p q : ℂ}
    (hx : x = ((m : ℂ) / (n : ℂ)) * p)
    (hy : y = ((m : ℂ) / (n : ℂ)) * q) (hpq : conj p = q) :
    conj x = y := by
  rw [hx, hy, map_mul, map_div₀, map_natCast, map_natCast, hpq]

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : GKModule.{u} Q.leviPair) (hreal : P.AdjointDefinedOverReal)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  [pA : EnoughProjectives (GKModule.{u} Q.ambientPair)]
  [pO : EnoughProjectives (GKModule.{u} (Q.compactOppositeParabolicPair hC hB))]
  [pL : EnoughProjectives (GKModule.{u} (Q.compactLieAtLeviGroup hC))]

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
  (GKModule.hermitianInductionComparison Q.compactPairRestriction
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
local notation "UM" => StableSubmodule.asGKModule (Q.oppositeInducedCompactSubmodule hC Z)

local notation "compactInclusion" => ofMap (Q.oppositeInducedCompactSubmodule hC Z).inclusion
  (Q.oppositeInducedCompactSubmodule hC Z).inclusion_intertwines
local notation "m" => (BK).map (compactInclusion) ≫ ((bD) Q.degree).inv.app (I)

include i₀ h₀ in
/-- The canonical parabolic comparison identifies the multiplicities of
each pair of compact types related by the determinant shift. Both
coefficient maps are isomorphisms on the relative chains for that type. -/
theorem comparison_compactHom_maps_isIso
    {d : CompactWeightData P} (C : BottomLayerCartan d Q)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hξ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction)
    (T : GKModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : d.h, T.action (A : P.k) v = (ξ + C.noncompactShift) A • v)
    (hpos : ∀ Y : positiveRootSubalgebra d.h d.positiveElement, T.action (Y : P.k) v = 0)
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (P.k ⧸ (Q.compactLeviTangent hC).toSubmodule))
      (P.k ⧸ (Q.compactLeviTangent hC).toSubmodule)) ≃ₗ[ℂ] ℂ)
    (E₀ : BK ≅ RK) (a : (W) ⟶ (X))
    (hmap : E₀.hom.app (UM) ≫ bottom = (m) ≫ (ResK).map a) :
    let F := (linearCoyoneda ℂ _).obj (op T)
    IsIso (F.map (m)) ∧ IsIso (F.map ((ResK).map a)) := by
  let F := (linearCoyoneda ℂ _).obj (op T)
  let H := Q.compactLeviTangent hC
  let M := Q.compactLeviTangentPair hC hB
  let hK := P.compactLiePair_preservesBracket hC
  let hM := Q.compactLieAtLeviGroup_preservesBracket hC
  haveI : IsIso (F.map ((BK).map (compactInclusion))) :=
    bernsteinCompactHom_map_isIso_of_relativeChainMap D hD hDfin S hS hSfin
      (Q.compactLiePairRestriction hC) hK hM hC hB T
      (P.compactLiePair_full hC) i₀ h₀ H M (Q.compactLeviTangentPair_adjoint hC hB)
      (Q.compactLeviTangentPair_inclusion hC hB) (Q.compactLieAtLeviGroup_adjoint_differential hC)
      (Q.compactLeviTangentPair_full hC hB) ℓB
      (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
      (CompactHecke.integralAtTrivial_one S hS j₀ hj₀) (compactInclusion) Q.degree
      (C.compactBottomLayer_relativeTensorChainMap_isIso S hS j₀ hj₀ Z param hχ τ ξ hξ hocc
        T hT v hv hcart hpos)
  haveI : IsIso (F.map (m)) := by
    rw [Functor.map_comp]
    infer_instance
  haveI : IsIso (F.map bottom) :=
    C.rightBottomLayer_compactHom_map_isIso D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ ε
      Z param hχ τ ξ hξ hocc T hT v hv hcart hpos
  haveI : IsIso (F.map (m) ≫ F.map ((ResK).map a)) := by
    rw [← Functor.map_comp, ← hmap, Functor.map_comp]
    infer_instance
  exact ⟨inferInstance, IsIso.of_isIso_comp_left (F.map (m)) (F.map ((ResK).map a))⟩

section

variable (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)

local notation "QT[" T "]" => Q.CompactOppositeNilradicalCoinvariants hC hB
  (Q.compactOppositeTypeCoefficient hC hB T)
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local instance imageSignatureTypeFinite (T : GKModule.{u} (P.compactLiePair hC))
    [FiniteDimensional ℂ T.V] :
    FiniteDimensional ℂ (Q.compactOppositeTypeCoefficient hC hB T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance imageSignatureQuotientAddGroup (T : GKModule.{u} (P.compactLiePair hC)) : AddCommGroup (QT[T]) := Submodule.Quotient.addCommGroup _
local instance imageSignatureSourceAddGroup : AddCommGroup (U) := TensorProduct.addCommGroup
local instance imageSignatureQuotientCoaction (T : GKModule.{u} (P.compactLiePair hC)) : TauCeti.Comodule ℂ B (QT[T]) :=
  Q.compactOppositeNilradicalCoinvariantCoaction hC hB
    (Q.compactOppositeTypeCoefficient hC hB T)
local instance imageSignatureSourceCoaction : TauCeti.Comodule ℂ B (U) :=
  Q.compactOppositeDeterminantLeviCoaction hC hB Z
local notation "M[" T "]" => TauCeti.Comodule.Hom ℂ B (QT[T]) (U)
local instance imageSignatureMultiplicityAddGroup (T : GKModule.{u} (P.compactLiePair hC)) : AddCommGroup (M[T]) :=
  Module.addCommMonoidToAddCommGroup ℂ

local notation "ev[" T "]" => evaluation (A := B) («U» := (QT[T])) (V := (U))
local notation "bS" => Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ

local notation "a[" E "]" => (E).hom.app (I) ≫ (RP).map (Q.normalizedOppositeToCoinduced Z)
local notation "sgn" => ((hermitianCohomologySign Q.degree : ℤ) : ℂ)
local notation "f[" E "," HA "]" => (sgn) • FP E δP ((HA).toDualMorphism hB Q.ambient_preservesBracket)
local notation "evW" => restrictedHermitianEvaluation (W) γP hC P.preservesBracket

/-- The compact bottom-layer map factors through the restriction of the
normalized parabolic comparison. -/
theorem compactComparison_leftBottomLayer_map
    (E₀ : BK ≅ RK)
    (hE₀ : Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀)
    (E : BP ≅ RP)
    (hmatch : ∀ Y : GKModule.{u} Q.ambientPair,
      (ResK).map (E.hom.app Y) =
        (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ)).hom.app Y)
    : E₀.hom.app (UM) ≫ bottom = m ≫ (ResK).map (a[E]) := by
  have hm := Q.bernsteinZuckermanMiddle_compactCoefficient_bottomLayer
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
    (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀ hE₀ Z
  dsimp only at hm
  rw [← hmatch (I)] at hm
  simpa only [Functor.map_comp, Category.assoc] using hm

/-- The fixed compact and ambient comparisons give both the actual
right bottom-layer map and the signed pairing on its left lifts. -/
theorem compactComparison_leftBottomLayer_identities
    (HA : (I).InvariantHermitianForm γQ)
    (E₀ : BK ≅ RK)
    (hE₀ : Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀)
    (E : BP ≅ RP)
    (hmatch : ∀ Y : GKModule.{u} Q.ambientPair,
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
    rw [hmatch (I)]
    exact hrest.symm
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
    (hmatch : ∀ Y : GKModule.{u} Q.ambientPair,
      (ResK).map (E.hom.app Y) =
        (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ)).hom.app Y)
    (hpair : ∀ (T : GKModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
      (hT : T.IsIrreducible) (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
      (hnd : bT.toForm.Nondegenerate)
      (hp : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re),
      Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
        i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E₀ bT hp) :
    let a := E.hom.app (I) ≫ (RP).map (Q.normalizedOppositeToCoinduced Z)
    P.ComparisonGeneratedByCompactTypes hreal hC a →
      ∃ H : (intertwinerImage a).InvariantHermitianForm γP,
        ∀ (T : GKModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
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
    {G S₁ Y : GKModule.{u} P.pairCoordinates}
    (k : G ⟶ (W)) (c : G ⟶ S₁) (i₁ : S₁ ⟶ (X)) (q₁ : S₁ ⟶ Y)
    (H : Y.InvariantHermitianForm γP)
    (hconn : ∀ a : ℂ ⊗[ℝ] A₀, a * a = a → a = 0 ∨ a = 1)
    (HA : (I).InvariantHermitianForm γQ)
    (E₀ : BK ≅ RK)
    (hE₀ : Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀)
    (E : BP ≅ RP)
    (hmatch : ∀ Y : GKModule.{u} Q.ambientPair,
      (ResK).map (E.hom.app Y) =
        (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ)).hom.app Y)
    (T : GKModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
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



private theorem compactBottomLayer_mappedLeviTensor_range_le
    (T : GKModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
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

include D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ pA pO pL in
/-- A submodule of the derived comparison image has a radical quotient
with one nondegenerate invariant form retaining all the matched compact
coefficient pairings. -/
theorem exists_bottomLayerComparison_radicalQuotient
    {d : CompactWeightData P} (C : BottomLayerCartan d Q)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (hZ : bZ.toForm.Nondegenerate) :
    ∃ (Y N : GKModule.{u} P.pairCoordinates) (i₁ : Y ⟶ (X)) (q₁ : Y ⟶ N)
      (H : N.InvariantHermitianForm γP),
      Function.Injective (linearMap i₁) ∧ Function.Surjective (linearMap q₁) ∧ H.toForm.Nondegenerate ∧
      LinearMap.range (linearMap i₁) ≤
        LinearMap.range (linearMap ((RP).map (Q.normalizedOppositeToCoinduced Z))) ∧
      ∀ (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀),
        τ.Occurs Z.coaction → C.IsLeviHighestWeight τ ξ → C.compactDominant (ξ + C.noncompactShift) →
        d.IsHighestWeight δ (ξ + C.noncompactShift) →
        let T := P.compactTypePairLift hC δ
        letI : FiniteDimensional ℂ T.V := Module.Finite.equiv ULift.moduleEquiv.symm
        ∃ (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
          (hp : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re) (E₀ : BK ≅ RK)
          (j : (M[T]) ⊗[ℂ] (QT[T]) →ₗ[ℂ] Y.V),
          Function.Bijective (fun f : T ⟶ (ResK).obj Y ↦ f ≫ (ResK).map q₁) ∧
          Function.Bijective (fun f : T ⟶ (ResK).obj Y ↦ f ≫ (ResK).map i₁) ∧
          Function.Injective ((linearMap q₁).comp j) ∧
          (∀ x, linearMap i₁ (j x) =
            Q.rightBottomLayerLeviTensorLift D hD hDfin S hS hSfin hC hB
              i₀ h₀ j₀ hj₀ Z T hreal bT hp E₀ x) ∧
          ∀ x y, H.toForm (linearMap q₁ (j x)) (linearMap q₁ (j y)) =
            ((Module.finrank ℂ (QT[T]) : ℂ) / (Module.finrank ℂ T.V : ℂ)) *
              (bS) ((ev[T]) x) ((ev[T]) y) := by
  classical
  let J := {p : LeviCompactType B × C.Weight × CompactType A₀ //
    p.1.Occurs Z.coaction ∧ C.IsLeviHighestWeight p.1 p.2.1 ∧
      C.compactDominant (p.2.1 + C.noncompactShift) ∧ d.IsHighestWeight p.2.2 (p.2.1 + C.noncompactShift)}
  let T (n : J) := P.compactTypePairLift hC n.val.2.2
  have hfin (n : J) : FiniteDimensional ℂ (T n).V := Module.Finite.equiv ULift.moduleEquiv.symm
  have hT (n : J) : (T n).IsIrreducible := P.compactTypePairLift_irreducible hC n.val.2.2
  have hsimple (n : J) : letI := (T n).coaction
      ∀ N : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) (T n).V, N = ⊥ ∨ N = ⊤ :=
    P.compactTypePairLift_simple hC n.val.2.2
  have href (n : J) :
      ∃ b : (T n).InvariantHermitianForm (P.compactLiePairConjugation hC hreal),
        ∀ t : (T n).V, t ≠ 0 → 0 < (b.toForm t t).re :=
    C.compactTypePairLift_exists_positive_reference n.val.2.2 _ n.property.2.2.2 n.property.2.2.1.1
  choose b hp using href
  have hb (n : J) := nondegenerate_of_diagonal_positive (b n).toForm (hp n)
  have hleviPairing := Q.exists_normalizedBottomLayerQuotientLeviPairing
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ
  obtain ⟨HA, hHA⟩ := hleviPairing
  have hcompactComparison := hHA φ
  obtain ⟨E₀, hE₀, hpair⟩ := hcompactComparison
  let ε := Q.compactLeviOppositeDualDeterminant hC hB φ
  have hmiddleIso := Q.exists_bernsteinZuckermanMiddle_ambientNatIso
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ ε
  obtain ⟨E, hE⟩ := hmiddleIso
  have hmap := Q.compactComparison_leftBottomLayer_map D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z φ E₀ hE₀ E hE
  let a := a[E]
  have haT (n : J) :
      Function.Bijective (fun j : T n ⟶ (BK).obj (UM) ↦ j ≫ m) ∧
      Function.Bijective (fun j : T n ⟶ (ResK).obj (W) ↦ j ≫ (ResK).map a) := by
    letI := hfin n
    have hliftHighest := P.compactTypePairLift_highest hC d n.val.2.2 _ n.property.2.2.2
    obtain ⟨v, hv, hcart, hpos⟩ := hliftHighest
    let K := (linearCoyoneda ℂ _).obj (op (T n))
    have hcomparisonIso := Q.comparison_compactHom_maps_isIso D hD hDfin S hS hSfin
        hC hB i₀ h₀ j₀ hj₀ Z C param hχ n.val.1 n.val.2.1 n.property.2.1 n.property.1
        (T n) (hT n) v hv hcart hpos ε E₀ a hmap
    obtain ⟨hm, ha⟩ := hcomparisonIso
    letI : IsIso (K.map (m)) := hm
    letI : IsIso (K.map ((ResK).map a)) := ha
    exact ⟨ConcreteCategory.bijective_of_isIso (K.map (m)),
      ConcreteCategory.bijective_of_isIso (K.map ((ResK).map a))⟩
  have hradicalQuotient :=
    P.exists_comparisonSubmoduleForm_of_compactMultiplicities hreal hC T hfin
      C.ambientConnected C.ambient_isLinearlyReductive a (f[E, HA]) (fun n ↦ (haT n).2) b hb hsimple
  obtain ⟨G, Y, k, c, i₁, HY, hk, hc, hi, he, hcast, hiT, hHY, _⟩ := hradicalQuotient
  have hquotientChoice := HY.exists_radicalQuotient hC P.preservesBracket
  obtain ⟨N, q₁, H, hq, hnd, hH⟩ := hquotientChoice
  refine ⟨Y, N, i₁, q₁, H, hi, hq, hnd, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    have hpreimageC := hc y
    obtain ⟨v, rfl⟩ := hpreimageC
    refine ⟨linearMap (E.hom.app (I)) (linearMap k v), ?_⟩
    exact LinearMap.congr_fun (congrArg linearMap he) v
  · intro τ ξ δ ho ht hd hδ
    let n : J := ⟨(τ, ξ, δ), ho, ht, hd, hδ⟩
    letI := hfin n
    have hcast' : LinearMap.range (homTensorEvaluation (T n) ((ResK).obj (W))) ≤
        LinearMap.range (linearMap k) := by
      rintro _ ⟨x, rfl⟩
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | tmul j t =>
        have hcastType := hcast n j
        obtain ⟨j₀, hj₀⟩ := hcastType
        exact ⟨linearMap j₀ t, LinearMap.congr_fun (congrArg linearMap hj₀) t⟩
    have htensorLift := Q.exists_selectedQuotient_leviTensorLift_of_range_le
      D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ φ k c i₁ q₁ H C.ambientConnected
      HA E₀ hE₀ E hE (T n) (hT n) (b n) (hp n)
      (hpair (T n) (hT n) (b n) (hb n) (hp n)) hZ hk he
      ((Q.compactBottomLayer_mappedLeviTensor_range_le D hD hDfin S hS hSfin
        hC hB i₀ h₀ j₀ hj₀ Z hreal (T n) (b n) (hp n)).trans hcast')
      (fun v w h ↦ (hH (linearMap c v) (linearMap c w)).trans (hHY v w h))
    obtain ⟨j, hj, hmap', hform⟩ := htensorLift
    let Φ := Q.compactBottomLayer_compactHomIsoLeviHom hC hB (T n) Z
      S hS j₀ hj₀ D hD hDfin hSfin i₀ h₀ ℓB
      (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
      (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)
    let s := Q.compactBottomLayerQuotientSection hC hB (T n) hreal (b n) (hp n)
    have hzero (p : T n ⟶ (ResK).obj Y) (hp₀ : p ≫ (ResK).map q₁ = 0) : p = 0 := by
      have hPpreimage := (haT n).2.surjective (p ≫ (ResK).map i₁)
      obtain ⟨u, hu⟩ := hPpreimage
      have hMpreimage := (haT n).1.surjective u
      obtain ⟨g, hg⟩ := hMpreimage
      have hPhiPreimage := (ConcreteCategory.bijective_of_isIso Φ.inv).surjective g
      obtain ⟨l, hl⟩ := hPhiPreimage
      have hgl : Φ.inv l ≫ m ≫ (ResK).map a = p ≫ (ResK).map i₁ := by
        have hfirst : Φ.inv l ≫ m = u :=
          (congrArg (fun v ↦ v ≫ m) hl).trans hg
        exact (Category.assoc (Φ.inv l) (m) ((ResK).map a)).symm.trans
          ((congrArg (fun v ↦ v ≫ (ResK).map a) hfirst).trans hu)
      have hjl (t : QT[T n]) : j (l ⊗ₜ[ℂ] t) = linearMap p (s t) := by
        apply hi
        let L := Q.compactBottomLayerLeviTensorLift D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ Z (T n) hreal (b n) (hp n)
        have hbottom := LinearMap.congr_fun (congrArg linearMap hmap) (L (l ⊗ₜ[ℂ] t))
        exact (hmap' (l ⊗ₜ[ℂ] t)).trans
          (hbottom.trans (LinearMap.congr_fun (congrArg linearMap hgl) (s t)))
      have hl₀ : l = 0 := by
        apply TauCeti.Comodule.Hom.ext
        intro t
        have hqj : ((linearMap q₁).comp j) (l ⊗ₜ[ℂ] t) = 0 := by
          exact (congrArg (linearMap q₁) (hjl t)).trans
            (LinearMap.congr_fun (congrArg linearMap hp₀) (s t))
        have ht₀ : l ⊗ₜ[ℂ] t = 0 := hj (hqj.trans (map_zero _).symm)
        have ht' := congrArg (ev[T n]) ht₀
        exact ht'.trans (map_zero (ev[T n]))
      have hpI : p ≫ (ResK).map i₁ = 0 :=
        hgl.symm.trans ((congrArg (fun t ↦ t ≫ m ≫ (ResK).map a)
          ((congrArg Φ.inv hl₀).trans (map_zero Φ.inv.hom))).trans Limits.zero_comp)
      exact (hiT n).injective (hpI.trans CategoryTheory.Limits.zero_comp.symm)
    have hqT : Function.Bijective (fun p : T n ⟶ (ResK).obj Y ↦ p ≫ (ResK).map q₁) := by
      refine ⟨?_, ?_⟩
      · intro p p' h
        apply sub_eq_zero.mp
        apply hzero
        rw [Preadditive.sub_comp]
        exact sub_eq_zero.mpr h
      · letI : Projective (T n) := projective_of_full_compact (P.compactLiePair_full hC)
          C.ambient_isLinearlyReductive (T n)
        letI : Epi ((ResK).map q₁) := epi_of_surjective _ hq
        intro p
        exact Projective.factors p ((ResK).map q₁)
    exact ⟨b n, hp n, E₀, j, hqT, hiT n, hj, hmap', hform⟩

/-- For a compact type whose multiplicity is preserved by the
comparison and the selected realization, the signed pairing on the
corresponding Levi tensors descends to the irreducible quotient. -/
theorem exists_selectedQuotient_pairing_on_leviTensor
    {S₁ Y : GKModule.{u} P.pairCoordinates} (i₁ : S₁ ⟶ (X)) (q₁ : S₁ ⟶ Y)
    (hi : Function.Injective (linearMap i₁)) (hY : Y.IsIrreducible)
    (hconn : ∀ a : ℂ ⊗[ℝ] A₀, a * a = a → a = 0 ∨ a = 1)
    (hred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀))
    (HA : (I).InvariantHermitianForm γQ)
    (E₀ : BK ≅ RK)
    (hE₀ : Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀)
    (E : BP ≅ RP)
    (hmatch : ∀ Y : GKModule.{u} Q.ambientPair,
      (ResK).map (E.hom.app Y) =
        (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ)).hom.app Y)
    (T : GKModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
    (hp : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (hs : letI := T.coaction; ∀ N : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) T.V, N = ⊥ ∨ N = ⊤)
    (hpair : Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E₀ bT hp)
    (hocc : ∃ j : T ⟶ (ResK).obj Y, j ≠ 0)
    (haT : Function.Bijective (fun j : T ⟶ (ResK).obj (W) ↦ j ≫ (ResK).map (a[E])))
    (hiT : Function.Surjective (fun j : T ⟶ (ResK).obj S₁ ↦ j ≫ (ResK).map i₁))
    (hqT : Function.Bijective (fun j : T ⟶ (ResK).obj S₁ ↦ j ≫ (ResK).map q₁))
    (hZ : bZ.toForm.Nondegenerate)
    (htensor : ∃ x : (M[T]) ⊗[ℂ] (QT[T]), (ev[T]) x ≠ 0) :
    ∃ H : Y.InvariantHermitianForm γP, H.toForm.Nondegenerate ∧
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
  have hformQuotient :=
    P.exists_form_on_selectedQuotient_of_compactMultiplicity hreal hC T hred hconn f a i₁ q₁
      hi hY hocc haT hiT hqT bT (nondegenerate_of_diagonal_positive bT.toForm hp) hs
  obtain ⟨G, k, c, H, hk, hc, hcast, hH⟩ := hformQuotient
  have hFm := Q.compactBottomLayer_mappedLeviTensor_range_le D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z hreal T bT hp
  have htensorLift := Q.exists_selectedQuotient_leviTensorLift_of_range_le
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ φ k c i₁ q₁ H hconn
    HA E₀ hE₀ E hmatch T hT bT hp hpair hZ hk hc (hFm.trans hcast) hH
  obtain ⟨j, hj, hright, hform⟩ := htensorLift
  let r : ℂ := (Module.finrank ℂ (QT[T]) : ℂ) / (Module.finrank ℂ T.V : ℂ)
  have hnondeg := Q.compactBottomLayerCoefficientTensor_nondegenerate S hS hC hB j₀ hj₀
    Z T hreal φ bZ bT hp hconn hT hZ
  have hsimple := Q.compactType_nilradicalCoinvariants_simple_of_connected hC hB T hconn
    hT hreal bT hp
  letI : Nontrivial (QT[T]) := hsimple.1
  letI : Nontrivial T.V := hT.1
  have hr : r ≠ 0 := div_ne_zero
    (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) («M» := (QT[T]))).ne')
    (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) («M» := T.V)).ne')
  have hH₀ : H.toForm ≠ 0 := by
    intro hzero
    obtain ⟨x, hx⟩ := htensor
    have hx₀ : x ≠ 0 := fun hz ↦ hx ((congrArg (ev[T]) hz).trans (map_zero (ev[T])))
    apply hx₀
    apply hnondeg.1 x
    intro y
    have hz := LinearMap.congr_fun (LinearMap.congr_fun hzero (linearMap q₁ (j x)))
      (linearMap q₁ (j y))
    exact (mul_eq_zero.mp ((hform x y).symm.trans hz)).resolve_left hr
  exact ⟨H, H.nondegenerate_of_irreducible_pair hC P.preservesBracket hY hH₀,
    j, hj, hright, hform⟩


/-- The occurrence of a matched compact type in the selected quotient
supplies the nonzero coefficient needed for the descended Hermitian form.
The bottom-layer lift keeps its signed pairing on the full coefficient
tensor space. -/
theorem exists_selectedQuotient_pairing_of_shifted_highestWeight
    {d : CompactWeightData P} (C : BottomLayerCartan d Q)
    {S₁ Y : GKModule.{u} P.pairCoordinates} (i₁ : S₁ ⟶ (X)) (q₁ : S₁ ⟶ Y)
    (hi : Function.Injective (linearMap i₁)) (hY : Y.IsIrreducible)
    (hred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀))
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hξ : C.IsLeviHighestWeight τ ξ) (hτ : τ.Occurs Z.coaction)
    (T : GKModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : d.h, T.action (A : P.k) v = (ξ + C.noncompactShift) A • v)
    (hpos : ∀ Y : positiveRootSubalgebra d.h d.positiveElement, T.action (Y : P.k) v = 0)
    (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
    (hp : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (hs : letI := T.coaction; ∀ N : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) T.V, N = ⊥ ∨ N = ⊤)
    (hocc : ∃ j : T ⟶ (ResK).obj Y, j ≠ 0)
    (hiT : Function.Surjective (fun j : T ⟶ (ResK).obj S₁ ↦ j ≫ (ResK).map i₁))
    (hqT : Function.Bijective (fun j : T ⟶ (ResK).obj S₁ ↦ j ≫ (ResK).map q₁))
    (hZ : bZ.toForm.Nondegenerate) :
    ∃ (E₀ : BK ≅ RK) (H : Y.InvariantHermitianForm γP), H.toForm.Nondegenerate ∧
      ∃ j : (M[T]) ⊗[ℂ] (QT[T]) →ₗ[ℂ] S₁.V,
        Function.Injective ((linearMap q₁).comp j) ∧
        (∀ x, linearMap i₁ (j x) =
          Q.rightBottomLayerLeviTensorLift D hD hDfin S hS hSfin hC hB
            i₀ h₀ j₀ hj₀ Z T hreal bT hp E₀ x) ∧
        ∀ x y, H.toForm (linearMap q₁ (j x)) (linearMap q₁ (j y)) =
          ((Module.finrank ℂ (QT[T]) : ℂ) / (Module.finrank ℂ T.V : ℂ)) *
            (bS) ((ev[T]) x) ((ev[T]) y) := by
  have hpairingChoice := Q.exists_normalizedBottomLayerQuotientLeviPairing
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ
  obtain ⟨HA, hHA⟩ := hpairingChoice
  have hcompactChoice := hHA φ
  obtain ⟨E₀, hE₀, hpair⟩ := hcompactChoice
  let ε := Q.compactLeviOppositeDualDeterminant hC hB φ
  have hambientChoice := Q.exists_bernsteinZuckermanMiddle_ambientNatIso D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε
  obtain ⟨E, hE⟩ := hambientChoice
  have hbottomIdentities := Q.compactComparison_leftBottomLayer_identities
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal φ HA E₀ hE₀ E hE
  obtain ⟨hmap, _⟩ := hbottomIdentities
  let F := (linearCoyoneda ℂ _).obj (op T)
  let a := a[E]
  have hm : IsIso (F.map (m)) ∧ IsIso (F.map ((ResK).map a)) :=
    Q.comparison_compactHom_maps_isIso D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z C param hχ τ ξ hξ hτ T hT v hv hcart hpos ε E₀ a hmap
  letI := hm.1
  letI := hm.2
  have haT : Function.Bijective (fun j : T ⟶ (ResK).obj (W) ↦ j ≫ (ResK).map a) :=
    ⟨(ModuleCat.mono_iff_injective (F.map ((ResK).map a))).mp inferInstance,
      (ModuleCat.epi_iff_surjective (F.map ((ResK).map a))).mp inferInstance⟩
  have htensor : ∃ x : (M[T]) ⊗[ℂ] (QT[T]), (ev[T]) x ≠ 0 := by
    obtain ⟨r, hr⟩ := hocc
    have hliftR := hqT.surjective r
    obtain ⟨t, ht⟩ := hliftR
    have hliftT := haT.surjective (t ≫ (ResK).map i₁)
    obtain ⟨j, hj⟩ := hliftT
    have hliftJ := (ModuleCat.epi_iff_surjective (F.map (m))).mp inferInstance j
    obtain ⟨f, hf⟩ := hliftJ
    have hf₀ : f ≠ 0 := by
      intro hz
      change f ≫ m = j at hf
      have hj₀ : j = 0 := hf.symm.trans
        ((congrArg (fun v : T ⟶ (BK).obj (UM) ↦ v ≫ m) hz).trans Limits.zero_comp)
      letI : Mono ((ResK).map i₁) := mono_of_injective _ hi
      have ht₀ : t = 0 := (cancel_mono ((ResK).map i₁)).mp
        (hj.symm.trans (((congrArg (fun k ↦ k ≫ (ResK).map a) hj₀).trans
          Limits.zero_comp).trans Limits.zero_comp.symm))
      exact hr (ht.symm.trans
        ((congrArg (fun k ↦ k ≫ (ResK).map q₁) ht₀).trans Limits.zero_comp))
    let Φ := Q.compactBottomLayer_compactHomIsoLeviHom hC hB T Z
      S hS j₀ hj₀ D hD hDfin hSfin i₀ h₀ ℓB
      (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
      (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)
    let g := Φ.hom f
    have hg : g ≠ 0 := fun hz ↦ hf₀ ((ModuleCat.mono_iff_injective Φ.hom).mp inferInstance
      (hz.trans (map_zero Φ.hom.hom).symm))
    have hg' : ∃ z, g z ≠ 0 := by
      by_contra! h
      exact hg (TauCeti.Comodule.Hom.ext h)
    obtain ⟨z, hz⟩ := hg'
    refine ⟨g ⊗ₜ[ℂ] z, ?_⟩
    change g z ≠ 0
    exact hz
  exact ⟨E₀, Q.exists_selectedQuotient_pairing_on_leviTensor
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ φ i₁ q₁ hi hY
    C.ambientConnected hred HA E₀ hE₀ E hE T hT bT hp hs
    (hpair T hT bT (nondegenerate_of_diagonal_positive bT.toForm hp) hp)
    hocc haT hiT hqT hZ htensor⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Containment of a left coefficient tensor in a fixed comparison
source yields a calibrated lift of the original full Levi isotypic
space. Its quotient pairing uses the comparison form already fixed
on the selected ambient irreducible. -/
theorem exists_selectedQuotient_calibrated_lift_of_range_le
    {d : CompactWeightData P} (C : BottomLayerCartan d Q)
    {V : Type u} [AddCommGroup V] [Module ℂ V] {Y : HarishChandraAction P V}
    (F : BottomLayerSubquotient Q Z Y)
    {G : GKModule.{u} P.pairCoordinates} (k : G ⟶ (W)) (c : G ⟶ F.source)
    (H : Y.toGKModule.InvariantHermitianForm γP)
    (HA : (I).InvariantHermitianForm γQ)
    (E₀ : BK ≅ RK)
    (hE₀ : Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀)
    (E : BP ≅ RP)
    (hmatch : ∀ Y : GKModule.{u} Q.ambientPair,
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
    ∃ j : τ.isotypic Z.coaction →ₗ[ℂ] F.source.V,
      (∀ v, linearMap F.inclusion (j v) ∈ LinearMap.range (linearMap (bottom))) ∧
      (∀ v, linearMap F.quotient (j v) ∈ δ.isotypic Y.compactAction) ∧
      ∀ v w, H.toForm (linearMap F.quotient (j v)) (linearMap F.quotient (j w)) =
        bZ.toForm (v : Z.V) (w : Z.V) := by
  intro T e
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  intro hpair hcast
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
  have hiso (x) : linearMap F.inclusion (j x) ∈ δ.isotypic (X).coaction := by
    exact (C.compactLift_homTensorEvaluation_range δ ((ResK).obj (X))).le
      (hrange ⟨x, (hj x).symm⟩)
  exact C.exists_calibrated_inducingLift_of_tensorLift Z T F C.ambient_isLinearlyReductive
    H φ bZ τ ξ hτ δ hT v hv hcart hpos bT hp j hjB hiso hform




private theorem comparison_isotypic_range_le_of_image
    {B₁ g : Type u} [CommRing B₁] [HopfAlgebra ℂ B₁] [LieRing g] [LieAlgebra ℂ g]
    {P₁ : PairCoordinates B₁ g} {T U₁ W₁ Z₁ : GKModule.{u} P₁} [Projective T]
    (k : U₁ ⟶ W₁) (a : W₁ ⟶ Z₁)
    (hi : Function.Injective (fun j : T ⟶ W₁ ↦ j ≫ a))
    (h : LinearMap.range (homTensorEvaluation T Z₁) ≤ LinearMap.range (linearMap (k ≫ a))) :
    LinearMap.range (homTensorEvaluation T W₁) ≤ LinearMap.range (linearMap k) := by
  let G := stableImage (morphism_intertwines (k ≫ a))
  let i : G.asGKModule ⟶ Z₁ := ofMap G.inclusion G.inclusion_intertwines
  let q := intertwinerToImage (k ≫ a)
  have hq : q ≫ i = k ≫ a := hom_ext rfl
  letI : Epi q := epi_of_surjective q (intertwinerToImage_surjective (k ≫ a))
  rintro _ ⟨x, rfl⟩
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul j v =>
    have hja : (linearMap (j ≫ a)).range ≤ (linearMap i).range := by
      rintro _ ⟨w, rfl⟩
      have hw := h ⟨(j ≫ a) ⊗ₜ[ℂ] w, rfl⟩
      obtain ⟨z, hz⟩ := hw
      exact ⟨linearMap q z, (DFunLike.congr_fun (congrArg linearMap hq) z).trans hz⟩
    obtain ⟨l, hl⟩ := exists_factor_of_range_le i Subtype.val_injective (j ≫ a) hja
    obtain ⟨lifted, hm⟩ := Projective.factors l q
    have hj : lifted ≫ k = j := by
      apply hi
      change (lifted ≫ k) ≫ a = j ≫ a
      rw [Category.assoc, ← hq, ← Category.assoc, hm, hl]
    exact ⟨linearMap lifted v, DFunLike.congr_fun (congrArg linearMap hj) v⟩

include D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ pA pO pL φ in
/-- It suffices to preserve the multiplicities of the matched compact
types that generate the required isotypic spaces in right cohomological
induction. The form on the selected quotient is fixed using those generators. -/
theorem exists_simultaneous_selectedQuotient_calibrated_lifts_of_generating_types
    {d : CompactWeightData P} (C : BottomLayerCartan d Q)
    {V : Type u} [AddCommGroup V] [Module ℂ V] (Y : HarishChandraAction P V)
    (hY : Y.IsIrreducible) (F : BottomLayerSubquotient Q Z Y)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (hZ : bZ.toForm.Nondegenerate)
    (generators : CompactType A₀ → Prop)
    (hocc : ∃ (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀),
      τ.Occurs Z.coaction ∧ C.IsLeviHighestWeight τ ξ ∧ C.compactDominant (ξ + C.noncompactShift) ∧
        d.IsHighestWeight δ (ξ + C.noncompactShift) ∧
        generators δ ∧ ∃ j : P.compactTypePairLift hC δ ⟶ (ResK).obj Y.toGKModule, j ≠ 0)
    (hfull : ∀ (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀),
      τ.Occurs Z.coaction → C.IsLeviHighestWeight τ ξ → C.compactDominant (ξ + C.noncompactShift) →
      d.IsHighestWeight δ (ξ + C.noncompactShift) → generators δ →
      Function.Surjective (fun j : P.compactTypePairLift hC δ ⟶ (ResK).obj F.source ↦
        j ≫ (ResK).map F.inclusion) ∧
      Function.Bijective (fun j : P.compactTypePairLift hC δ ⟶ (ResK).obj F.source ↦
        j ≫ (ResK).map F.quotient))
    (hgen : ∀ (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀),
      τ.Occurs Z.coaction → C.IsLeviHighestWeight τ ξ → C.compactDominant (ξ + C.noncompactShift) →
      d.IsHighestWeight δ (ξ + C.noncompactShift) →
      LinearMap.range (homTensorEvaluation (P.compactTypePairLift hC δ) ((ResK).obj (X))) ≤
        Submodule.span ℂ (Set.range fun g :
          UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀) ×
            (Σ j : {j : LeviCompactType B × C.Weight × CompactType A₀ //
                j.1.Occurs Z.coaction ∧ C.IsLeviHighestWeight j.1 j.2.1 ∧
                  C.compactDominant (j.2.1 + C.noncompactShift) ∧
                  d.IsHighestWeight j.2.2 (j.2.1 + C.noncompactShift) ∧ generators j.2.2},
              (P.compactTypePairLift hC j.val.2.2 ⟶ (ResK).obj (X)) ×
                (P.compactTypePairLift hC j.val.2.2).V) ↦
          UniversalEnvelopingAlgebra.lift ℂ (X).action g.1
            (linearMap g.2.2.1 g.2.2.2))) :
    ∃ H : Y.toGKModule.InvariantHermitianForm γP, H.toForm.Nondegenerate ∧
      ∀ (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀),
        τ.Occurs Z.coaction → C.IsLeviHighestWeight τ ξ → C.compactDominant (ξ + C.noncompactShift) →
        d.IsHighestWeight δ (ξ + C.noncompactShift) →
        ∃ j : τ.isotypic Z.coaction →ₗ[ℂ] F.source.V,
          (∀ v, linearMap F.inclusion (j v) ∈ LinearMap.range (linearMap (bottom))) ∧
          (∀ v, linearMap F.quotient (j v) ∈ δ.isotypic Y.compactAction) ∧
          ∀ v w, H.toForm (linearMap F.quotient (j v)) (linearMap F.quotient (j w)) =
            bZ.toForm (v : Z.V) (w : Z.V) := by
  classical
  let J := {p : LeviCompactType B × C.Weight × CompactType A₀ //
    p.1.Occurs Z.coaction ∧ C.IsLeviHighestWeight p.1 p.2.1 ∧
      C.compactDominant (p.2.1 + C.noncompactShift) ∧
      d.IsHighestWeight p.2.2 (p.2.1 + C.noncompactShift)}
  let τ (n : J) := n.val.1
  let ξ (n : J) := n.val.2.1
  let δ (n : J) := n.val.2.2
  let T (n : J) := P.compactTypePairLift hC (δ n)
  have hfin (n : J) : FiniteDimensional ℂ (T n).V :=
    Module.Finite.equiv
      (ULift.moduleEquiv : (T n).V ≃ₗ[ℂ] (Fin (δ n).dim → ℂ)).symm
  have hT (n : J) : (T n).IsIrreducible := P.compactTypePairLift_irreducible hC (δ n)
  have hsimple (n : J) : letI := (T n).coaction
      ∀ N : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) (T n).V, N = ⊥ ∨ N = ⊤ :=
    P.compactTypePairLift_simple hC (δ n)
  have hrefs (n : J) :
      ∃ b : (T n).InvariantHermitianForm (P.compactLiePairConjugation hC hreal),
        ∀ v : (T n).V, v ≠ 0 → 0 < (b.toForm v v).re :=
    C.compactTypePairLift_exists_positive_reference (δ n) _ n.property.2.2.2 n.property.2.2.1.1
  choose b hp using hrefs
  obtain ⟨τ₀, ξ₀, δ₀, hτocc₀, hτ₀, hdom₀, hδ₀, hgen₀, hδocc₀⟩ := hocc
  let n₀ : J := ⟨(τ₀, ξ₀, δ₀), hτocc₀, hτ₀, hdom₀, hδ₀⟩
  have hsourceChoice := Q.exists_normalizedBottomLayerQuotientLeviPairing
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ
  obtain ⟨HA, hHA⟩ := hsourceChoice
  have hsignedChoice := hHA φ
  obtain ⟨E₀, hE₀, hpair⟩ := hsignedChoice
  let ε := Q.compactLeviOppositeDualDeterminant hC hB φ
  have hmiddleChoice := Q.exists_bernsteinZuckermanMiddle_ambientNatIso D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε
  obtain ⟨E, hE⟩ := hmiddleChoice
  have hmap := Q.compactComparison_leftBottomLayer_map D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z φ E₀ hE₀ E hE
  let a := a[E]
  have haT (n : J) : Function.Bijective
      (fun j : T n ⟶ (ResK).obj (W) ↦ j ≫ (ResK).map a) := by
    letI := hfin n
    have hchosenVector :=
      P.compactTypePairLift_highest hC d (δ n) _ n.property.2.2.2
    obtain ⟨v, hv, hcart, hpos⟩ := hchosenVector
    let K := (linearCoyoneda ℂ _).obj (op (T n))
    haveI : IsIso (K.map ((ResK).map a)) :=
      (Q.comparison_compactHom_maps_isIso D hD hDfin S hS hSfin
        hC hB i₀ h₀ j₀ hj₀ Z C param hχ (τ n) (ξ n) n.property.2.1 n.property.1
        (T n) (hT n) v hv hcart hpos ε E₀ a hmap).2
    exact ⟨(ModuleCat.mono_iff_injective (K.map ((ResK).map a))).mp inferInstance,
      (ModuleCat.epi_iff_surjective (K.map ((ResK).map a))).mp inferInstance⟩
  let J₀ := {j : LeviCompactType B × C.Weight × CompactType A₀ //
    j.1.Occurs Z.coaction ∧ C.IsLeviHighestWeight j.1 j.2.1 ∧
      C.compactDominant (j.2.1 + C.noncompactShift) ∧
      d.IsHighestWeight j.2.2 (j.2.1 + C.noncompactShift) ∧ generators j.2.2}
  let r (n : J₀) : J := ⟨n.val, n.property.1, n.property.2.1, n.property.2.2.1, n.property.2.2.2.1⟩
  let g₀ : J₀ := ⟨n₀.val, hτocc₀, hτ₀, hdom₀, hδ₀, hgen₀⟩
  have hm (n : J₀) := hfull (τ (r n)) (ξ (r n)) (δ (r n)) (r n).property.1
    (r n).property.2.1 (r n).property.2.2.1 (r n).property.2.2.2 n.property.2.2.2.2
  have hb (n : J) := nondegenerate_of_diagonal_positive (b n).toForm (hp n)
  have hchosenQuotient :=
    P.exists_form_on_selectedQuotient_of_compactMultiplicities hreal hC (T ∘ r) (fun n ↦ hfin (r n))
      C.ambient_isLinearlyReductive C.ambientConnected (f[E, HA]) a F.inclusion F.quotient
      F.injective hY ⟨g₀, hδocc₀⟩ (fun n ↦ haT (r n)) (fun n ↦ (hm n).1) (fun n ↦ (hm n).2)
      (fun n ↦ b (r n)) (fun n ↦ hb (r n)) (fun n ↦ hsimple (r n))
  obtain ⟨G, k, c, H, hk, hc, hcast, hH⟩ := hchosenQuotient
  have hcast' (n : J) : LinearMap.range (homTensorEvaluation (T n) ((ResK).obj (W))) ≤
      LinearMap.range (linearMap k) := by
    letI := hfin n
    letI : Projective (T n) := projective_of_full_compact (P.compactLiePair_full hC)
      C.ambient_isLinearlyReductive (T n)
    apply comparison_isotypic_range_le_of_image ((ResK).map k) ((ResK).map a) (haT n).injective
    apply (hgen (τ n) (ξ n) (δ n) n.property.1 n.property.2.1 n.property.2.2.1 n.property.2.2.2).trans
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, j, f, v⟩, rfl⟩
    have hmapPreimage := (haT (r j)).surjective f
    obtain ⟨f₀, hf₀⟩ := hmapPreimage
    have htensorPreimage := hcast j ⟨f₀ ⊗ₜ[ℂ] v, rfl⟩
    obtain ⟨w, hw⟩ := htensorPreimage
    let p := k ≫ a
    refine ⟨UniversalEnvelopingAlgebra.lift ℂ G.action u w, ?_⟩
    change linearMap p (UniversalEnvelopingAlgebra.lift ℂ G.action u w) =
      UniversalEnvelopingAlgebra.lift ℂ (X).action u (linearMap f v)
    exact (enveloping_action_natural (linearMap p) (morphism_intertwines p).1 u w).trans
      (congrArg (UniversalEnvelopingAlgebra.lift ℂ (X).action u)
        ((congrArg (linearMap a) hw).trans (LinearMap.congr_fun (congrArg linearMap hf₀) v)))
  have hlift (n : J) : ∃ j : (τ n).isotypic Z.coaction →ₗ[ℂ] F.source.V,
      (∀ v, linearMap F.inclusion (j v) ∈ LinearMap.range (linearMap (bottom))) ∧
      (∀ v, linearMap F.quotient (j v) ∈ (δ n).isotypic Y.compactAction) ∧
      ∀ v w, H.toForm (linearMap F.quotient (j v)) (linearMap F.quotient (j w)) =
        bZ.toForm (v : Z.V) (w : Z.V) := by
    letI := hfin n
    exact Q.exists_selectedQuotient_calibrated_lift_of_range_le
      D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ φ C F k c H HA E₀ hE₀ E hE
      hZ hk hc hH (τ n) (ξ n) n.property.2.1 (δ n) n.property.2.2.2 (b n) (hp n)
      (hpair (T n) (hT n) (b n) (hb n) (hp n))
      ((Q.compactBottomLayer_mappedLeviTensor_range_le D hD hDfin S hS hSfin
        hC hB i₀ h₀ j₀ hj₀ Z hreal (T n) (b n) (hp n)).trans (hcast' n))
  have hH₀ : H.toForm ≠ 0 := by
    intro hz
    let Eₗ : FiniteCoalgebraDecomposition B := ⟨κ, inferInstance, S, hS, hSfin, j₀, hj₀⟩
    have hnd := C.inducingIsotypic_nondegenerate_of_dominantShift Z Eₗ bZ hZ τ₀ ξ₀ hτ₀ hdom₀
    letI := τ₀.action
    letI := Z.coaction
    obtain ⟨g, hg⟩ := hτocc₀
    have hvalue : ∃ v, g v ≠ 0 := by
      by_contra! h
      exact hg (LinearMap.ext h)
    obtain ⟨v, hv⟩ := hvalue
    let w : τ₀.isotypic Z.coaction := ⟨g v, le_iSup (fun f ↦ LinearMap.range f.toLinearMap) g
      ⟨v, rfl⟩⟩
    have hchosenLift := hlift n₀
    obtain ⟨j, _, _, hj⟩ := hchosenLift
    apply hv
    apply congrArg Subtype.val (hnd.1 w ?_)
    intro t
    exact (hj w t).symm.trans (LinearMap.congr_fun
      (LinearMap.congr_fun hz (linearMap F.quotient (j w))) (linearMap F.quotient (j t)))
  exact ⟨H, H.nondegenerate_of_irreducible_pair hC P.preservesBracket
    (show Y.toGKModule.IsIrreducible from hY) hH₀,
    fun τ ξ δ hτocc hτ hdom hδ ↦ hlift ⟨(τ, ξ, δ), hτocc, hτ, hdom, hδ⟩⟩


include D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ pA pO pL φ in
/-- If the selected realization retains the full multiplicities of the
matched compact types, all shifted Levi isotypic spaces have calibrated
bottom-layer lifts for a single invariant Hermitian form. -/
theorem exists_simultaneous_selectedQuotient_calibrated_lifts
    {d : CompactWeightData P} (C : BottomLayerCartan d Q)
    {V : Type u} [AddCommGroup V] [Module ℂ V] (Y : HarishChandraAction P V)
    (hY : Y.IsIrreducible) (F : BottomLayerSubquotient Q Z Y)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (hZ : bZ.toForm.Nondegenerate)
    (hocc : ∃ (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀),
      τ.Occurs Z.coaction ∧ C.IsLeviHighestWeight τ ξ ∧ C.compactDominant (ξ + C.noncompactShift) ∧
        d.IsHighestWeight δ (ξ + C.noncompactShift) ∧
        ∃ j : P.compactTypePairLift hC δ ⟶ (ResK).obj Y.toGKModule, j ≠ 0)
    (hfull : ∀ (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀),
      τ.Occurs Z.coaction → C.IsLeviHighestWeight τ ξ → C.compactDominant (ξ + C.noncompactShift) →
      d.IsHighestWeight δ (ξ + C.noncompactShift) →
      Function.Surjective (fun j : P.compactTypePairLift hC δ ⟶ (ResK).obj F.source ↦
        j ≫ (ResK).map F.inclusion) ∧
      Function.Bijective (fun j : P.compactTypePairLift hC δ ⟶ (ResK).obj F.source ↦
        j ≫ (ResK).map F.quotient)) :
    ∃ H : Y.toGKModule.InvariantHermitianForm γP, H.toForm.Nondegenerate ∧
      ∀ (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀),
        τ.Occurs Z.coaction → C.IsLeviHighestWeight τ ξ → C.compactDominant (ξ + C.noncompactShift) →
        d.IsHighestWeight δ (ξ + C.noncompactShift) →
        ∃ j : τ.isotypic Z.coaction →ₗ[ℂ] F.source.V,
          (∀ v, linearMap F.inclusion (j v) ∈ LinearMap.range (linearMap (bottom))) ∧
          (∀ v, linearMap F.quotient (j v) ∈ δ.isotypic Y.compactAction) ∧
          ∀ v w, H.toForm (linearMap F.quotient (j v)) (linearMap F.quotient (j w)) =
            bZ.toForm (v : Z.V) (w : Z.V) := by
  apply Q.exists_simultaneous_selectedQuotient_calibrated_lifts_of_generating_types
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ φ C Y hY F param hχ hZ
    (fun _ ↦ True)
  · obtain ⟨τ, ξ, δ, hτocc, hτ, hdom, hδ, hj⟩ := hocc
    exact ⟨τ, ξ, δ, hτocc, hτ, hdom, hδ, trivial, hj⟩
  · exact fun τ ξ δ ho ht hd hδ _ ↦ hfull τ ξ δ ho ht hd hδ
  · intro τ ξ δ ho ht hd hδ
    rintro _ ⟨w, rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | tmul f x =>
      refine Submodule.subset_span (R := ℂ) («M» := (X).V) ?_
      refine ⟨⟨1, ⟨(τ, ξ, δ), ho, ht, hd, hδ, trivial⟩, f, x⟩, ?_⟩
      change UniversalEnvelopingAlgebra.lift ℂ (X).action 1 (linearMap f x) = linearMap f x
      exact LinearMap.congr_fun (map_one (UniversalEnvelopingAlgebra.lift ℂ (X).action))
        (linearMap f x)

end
end ClassicalFPP.ProperThetaStableParabolic
