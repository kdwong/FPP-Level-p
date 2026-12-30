import ClassicalFPP.AmbientBottomLayerImagePositive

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

omit [EnoughProjectives (Representations.{0} (Q.compactOppositeParabolicPair hC hB))] in
/-- The actual right bottom-layer pairing is the transport of the ambient
left-derived pairing for every invariant inducing Hermitian form. -/
theorem rightBottomLayerHermitianTransport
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
    let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
    let U := Q.oppositeInducedCompactSubmodule hC Z
    let i : U.asGK ⟶ (ResM).obj I :=
      ofMap U.inclusion U.inclusion_intertwines
    let m := (BK).map i ≫ ((bD) Q.degree).inv.app I
    let X := Q.rightCohomologicalInduction Q.degree Z
    let T : (BP).obj I ≅ X :=
      E.app I ≪≫ (RP).mapIso (asIso (Q.normalizedOppositeToCoinduced Z))
    let fL := FP E δP (HA.toDualMorphism hB Q.ambient_preservesBracket)
    let fR : X ⟶ (HP).obj (op X) :=
      T.inv ≫ fL ≫ (HP).map T.inv.op
    let bottom := Q.rightCohomologicalInductionBottomLayerMap hC Z hB
    ∀ v w : ((BK).obj U.asGK).V,
      restrictedHermitianEvaluation X γP hC P.preservesBracket
          (linearMap fR (linearMap bottom (linearMap (E₀.hom.app U.asGK) v)))
          (linearMap bottom (linearMap (E₀.hom.app U.asGK) w)) =
        restrictedHermitianEvaluation ((BP).obj I) γP hC P.preservesBracket
          (linearMap fL (linearMap m v)) (linearMap m w) := by
  intro I U i m X T fL fR bottom v w
  have hmap := Q.rightBottomLayerMap_eq_ambientTransport
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z φ E₀ hE₀ E hE
  dsimp only at hmap
  have hm (x : ((BK).obj U.asGK).V) :
      linearMap bottom (linearMap (E₀.hom.app U.asGK) x) =
        linearMap T.hom (linearMap m x) := by
    have h := LinearMap.congr_fun (congrArg linearMap hmap) x
    simp only [linearMap_comp, LinearMap.comp_apply] at h
    change _ = linearMap T.hom (linearMap m x) at h
    exact h
  have hpre (x : ((BK).obj U.asGK).V) :
      linearMap T.inv (linearMap bottom (linearMap (E₀.hom.app U.asGK) x)) =
        linearMap m x := by
    calc
      _ = linearMap T.inv (linearMap T.hom (linearMap m x)) :=
        congrArg (linearMap T.inv) (hm x)
      _ = _ := by
        have h := congrArg linearMap T.hom_inv_id
        simpa only [linearMap_comp, LinearMap.comp_apply, linearMap_id,
          LinearMap.id_apply] using LinearMap.congr_fun h (linearMap m x)
  have heval (y z : X.V) :
      restrictedHermitianEvaluation X γP hC P.preservesBracket (linearMap fR y) z =
        restrictedHermitianEvaluation ((BP).obj I) γP hC P.preservesBracket
          (linearMap fL (linearMap T.inv y)) (linearMap T.inv z) := by
    simp only [fR, linearMap_comp, LinearMap.comp_apply]
    exact restrictedHermitianDualFunctor_evaluation γP hC P.preservesBracket
      T.inv _ z
  rw [heval, hpre v, hpre w]

end ClassicalFPP.ProperThetaStableParabolic
