import ClassicalFPP.CompactBottomLayerAllTypesPositive
import ClassicalFPP.CohomologicalBottomLayerPairing

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

set_option maxHeartbeats 10000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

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

omit [EnoughProjectives (Representations.{0} (Q.compactOppositeParabolicPair hC hB))] in
/-- The actual right bottom-layer map is the compact derived inclusion followed
by the determinant-normalized ambient comparison and normalized coinduction. -/
theorem rightBottomLayerMap_eq_ambientTransport
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (E₀ : BK ≅ RK)
    (hE₀ : Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀)
    (E : BP ≅ RP)
    (hE : ∀ X : Representations.{0} Q.ambientPair,
      (ResK).map (E.hom.app X) =
        (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ)).hom.app X) :
    let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
    let U := Q.oppositeInducedCompactSubmodule hC Z
    let i : U.asGK ⟶ (ResM).obj I :=
      ofMap U.inclusion U.inclusion_intertwines
    let m := (BK).map i ≫ ((bD) Q.degree).inv.app I
    let t := E.hom.app I ≫ (RP).map (Q.normalizedOppositeToCoinduced Z)
    E₀.hom.app U.asGK ≫ Q.rightCohomologicalInductionBottomLayerMap hC Z hB =
      m ≫ (ResK).map t := by
  intro I U i m t
  have h := Q.bernsteinZuckermanMiddle_compactCoefficient_bottomLayer
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
    (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀ hE₀ Z
  dsimp only at h
  rw [← hE I] at h
  simpa only [m, t, Functor.map_comp, Category.assoc] using h

/-- The signed ambient left-derived form is positive on the image of the
actual compact bottom-layer map, with the same determinant normalization on
all compact types. -/
theorem exists_ambientBottomLayerImage_positive
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (hrealPoints : ∀ a b : A₀,
      (∀ p : A₀ →ₐ[ℝ] ℝ, p a = p b) → a = b)
    (hforms : ∀ τ : CompactType A₀,
      ∃ bT : (P.compactTypeGKModule hC τ).InvariantHermitianForm
          (P.compactLiePairConjugation hC hreal),
        ∀ t : (P.compactTypeGKModule hC τ).V,
          t ≠ 0 → 0 < (bT.toForm t t).re)
    (hposZ : ∀ z : Z.V, z ≠ 0 → 0 < (bZ.toForm z z).re) :
    ∃ HA : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
        (Q.ambientPairConjugation hreal),
      ∃ E₀ : BK ≅ RK, ∃ E : BP ≅ RP,
      Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
        i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀ ∧
      (∀ X : Representations.{0} Q.ambientPair,
        (ResK).map (E.hom.app X) =
          (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
            hC hB i₀ h₀ j₀ hj₀
            (Q.compactLeviOppositeDualDeterminant hC hB φ)).hom.app X) ∧
      let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
      let U := Q.oppositeInducedCompactSubmodule hC Z
      let i : U.asGK ⟶ (ResM).obj I :=
        ofMap U.inclusion U.inclusion_intertwines
      let m := (BK).map i ≫ ((bD) Q.degree).inv.app I
      let t := E.hom.app I ≫ (RP).map (Q.normalizedOppositeToCoinduced Z)
      E₀.hom.app U.asGK ≫ Q.rightCohomologicalInductionBottomLayerMap hC Z hB =
        m ≫ (ResK).map t ∧
      ∀ y ∈ LinearMap.range (linearMap m), y ≠ 0 →
        0 < ((((hermitianCohomologySign Q.degree : ℤ) : ℂ) •
          restrictedHermitianFunctorEvaluation ((BP).obj I) γP hC P.preservesBracket
            (linearMap (FP E δP (HA.toDualMorphism hB Q.ambient_preservesBracket)) y)
            y).re) := by
  let l := ℓA
  let lB := ℓB
  have hl := CompactHecke.integralAtTrivial_left D hD i₀ h₀
  have h₁ := CompactHecke.integralAtTrivial_one D hD i₀ h₀
  have hlB := CompactHecke.integralAtTrivial_left S hS j₀ hj₀
  have h₁B := CompactHecke.integralAtTrivial_one S hS j₀ hj₀
  obtain ⟨HA, hHA⟩ := Q.exists_signedDerivedForm_positive D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z hreal bZ hrealPoints hforms hposZ
  obtain ⟨E₀, hE₀, hpos⟩ := hHA φ
  obtain ⟨E, hE, _⟩ := Q.exists_leftBottomLayer_pairing_of_compactComparison
    D hD hDfin S hS hSfin hC hB hreal l hl h₁ lB hlB h₁B
    i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀ hE₀
  have hmatch (X : Representations.{0} Q.ambientPair) :
      (ResK).map (E.hom.app X) =
        (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀
          (Q.compactLeviOppositeDualDeterminant hC hB φ)).hom.app X := by
    have hrest := Q.bernsteinZuckermanMiddle_compactCoefficient_restriction
      D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
      (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀ hE₀ X
    apply (cancel_mono (((zD) Q.degree).hom.app X)).mp
    rw [hE X, ← hrest]
  refine ⟨HA, E₀, E, hE₀, hmatch, ?_⟩
  intro I U i m t
  constructor
  · exact Q.rightBottomLayerMap_eq_ambientTransport
      D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z
      φ E₀ hE₀ E hmatch
  · intro y hy hne
    exact Q.derivedHermitianInductionPairing_positive_on_bottomLayerImage
      D hD hDfin S hS hSfin hC hB hreal l hl h₁ lB hlB h₁B
      Z E E₀ HA (hE I) hpos y hy hne

/-- If normalized opposite induction identifies with normalized coinduction,
the transported signed pairing is positive on the image of the actual right
bottom-layer map. -/
theorem exists_rightBottomLayerImage_positive
    [IsIso (Q.normalizedOppositeToCoinduced Z)]
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (hrealPoints : ∀ a b : A₀,
      (∀ p : A₀ →ₐ[ℝ] ℝ, p a = p b) → a = b)
    (hforms : ∀ τ : CompactType A₀,
      ∃ bT : (P.compactTypeGKModule hC τ).InvariantHermitianForm
          (P.compactLiePairConjugation hC hreal),
        ∀ t : (P.compactTypeGKModule hC τ).V,
          t ≠ 0 → 0 < (bT.toForm t t).re)
    (hposZ : ∀ z : Z.V, z ≠ 0 → 0 < (bZ.toForm z z).re) :
    ∃ HA : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
        (Q.ambientPairConjugation hreal),
      ∃ E : BP ≅ RP,
      let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
      let T : (BP).obj I ≅ Q.rightCohomologicalInduction Q.degree Z :=
        E.app I ≪≫ (RP).mapIso (asIso (Q.normalizedOppositeToCoinduced Z))
      ∀ y ∈ LinearMap.range
          (linearMap (Q.rightCohomologicalInductionBottomLayerMap hC Z hB)),
        y ≠ 0 →
        0 < ((((hermitianCohomologySign Q.degree : ℤ) : ℂ) •
          restrictedHermitianFunctorEvaluation ((BP).obj I) γP hC P.preservesBracket
            (linearMap (FP E δP (HA.toDualMorphism hB Q.ambient_preservesBracket))
              (linearMap T.inv y)) (linearMap T.inv y)).re) := by
  obtain ⟨HA, E₀, E, _, _, hbridge⟩ :=
    Q.exists_ambientBottomLayerImage_positive D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Z hreal bZ φ hrealPoints hforms hposZ
  dsimp only at hbridge
  obtain ⟨hmap, hpos⟩ := hbridge
  refine ⟨HA, E, ?_⟩
  intro I T y hy hne
  let U := Q.oppositeInducedCompactSubmodule hC Z
  let i : U.asGK ⟶ (ResM).obj I :=
    ofMap U.inclusion U.inclusion_intertwines
  let m := (BK).map i ≫ ((bD) Q.degree).inv.app I
  obtain ⟨v, rfl⟩ := hy
  let w := linearMap (E₀.inv.app U.asGK) v
  have hw : linearMap (E₀.hom.app U.asGK) w = v := by
    have h := congrArg linearMap ((E₀.app U.asGK).inv_hom_id)
    simpa only [w, linearMap_comp, LinearMap.comp_apply, linearMap_id,
      LinearMap.id_apply, Iso.app_hom, Iso.app_inv] using LinearMap.congr_fun h v
  have hmove : linearMap (Q.rightCohomologicalInductionBottomLayerMap hC Z hB) v =
      linearMap T.hom (linearMap m w) := by
    have h := LinearMap.congr_fun (congrArg linearMap hmap) w
    simp only [linearMap_comp, LinearMap.comp_apply] at h
    rw [hw] at h
    exact h
  have hmw : linearMap m w ≠ 0 := by
    intro hz
    apply hne
    rw [hmove, hz, map_zero]
  have hpre : linearMap T.inv
      (linearMap (Q.rightCohomologicalInductionBottomLayerMap hC Z hB) v) =
      linearMap m w := by
    rw [hmove]
    have h := congrArg linearMap T.hom_inv_id
    simpa only [linearMap_comp, LinearMap.comp_apply, linearMap_id,
      LinearMap.id_apply] using LinearMap.congr_fun h (linearMap m w)
  rw [hpre]
  exact hpos (linearMap m w) ⟨w, rfl⟩ hmw

end ClassicalFPP.ProperThetaStableParabolic
