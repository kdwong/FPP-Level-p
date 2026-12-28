import ClassicalFPP.ComparisonMultiplicityDescent
import ClassicalFPP.ComparisonTensorLift

noncomputable section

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

set_option allowUnsafeReducibility true in
attribute [local irreducible] derivedHermitianComparisonNatIso
  bernsteinDerived_compactLieIso zuckermanDerived_compactLieIso
  bernsteinFunctor zuckermanFunctor bernsteinDerived zuckermanDerived
  bernsteinDerivedFormMap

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
local notation "bD" => Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB
  (CompactHecke.localUnit S hS (Singleton.singleton j₀))
  (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
  (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)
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
local notation "X" => Q.rightCohomologicalInduction Q.degree Z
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

include D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ pA pO pL in
/-- A submodule of the derived comparison image has a radical quotient
with one nondegenerate invariant form retaining all the matched compact
coefficient pairings. -/
theorem exists_bottomLayerComparison_radicalQuotient
    {d : CompactWeightData P} (C : BottomLayerCartan d Q)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (hZ : bZ.toForm.Nondegenerate) :
    ∃ (Y N : Representations.{u} P.pairCoordinates) (i₁ : Y ⟶ (X)) (q₁ : Y ⟶ N)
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
    have hqT : Function.Bijective (fun p : T n ⟶ (ResK).obj Y ↦ p ≫ (ResK).map q₁) := by
      letI : Projective (T n) := projective_of_full_compact (P.compactLiePair_full hC)
        C.ambient_isLinearlyReductive (T n)
      letI : Epi ((ResK).map q₁) := epi_of_surjective _ hq
      refine postcompose_bijective_of_detected_lifts ((ResK).map i₁) ((ResK).map q₁)
        (m) ((ResK).map a) (fun l ↦ Φ.inv l)
        (ConcreteCategory.bijective_of_isIso Φ.inv).surjective (map_zero Φ.inv.hom)
        (haT n).1.surjective (haT n).2.surjective (hiT n).injective ?_
      intro l p hgl hp₀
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
      exact hl₀
    exact ⟨b n, hp n, E₀, j, hqT, hiT n, hj, hmap', hform⟩

end
end ClassicalFPP.ProperThetaStableParabolic
