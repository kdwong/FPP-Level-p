import ClassicalFPP.CompactBottomLayerSignedRawIdentity
import ClassicalFPP.RightBottomLayerTensorLift
import ClassicalFPP.CompactBottomLayerNormalizedRestriction
import ClassicalFPP.CompactBottomLayerTensorNondegenerate
import ClassicalFPP.NormalizedLeftDerivedHermitianRadical
import ClassicalFPP.RightBottomLayerComparisonCompat

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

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

  [pA : EnoughProjectives (Representations.{0} Q.ambientPair)]
  [pO : EnoughProjectives (Representations.{0} (Q.compactOppositeParabolicPair hC hB))]
  [pL : EnoughProjectives (Representations.{0} (Q.compactLieAtLeviGroup hC))]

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

local notation "X" => Q.rightCohomologicalInduction Q.degree Z
local notation "bottom" => Q.rightCohomologicalInductionBottomLayerMap hC Z hB
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)


local notation "I" => Q.oppositeInducedPair (Q.normalizedLevi Z)
local notation "gI" => compactLieInducedGenerator Q.oppositeParabolic
  (LieHom.comp (Representations.action (Q.normalizedLevi Z)) Q.oppositeLeviProjection)

variable (T : Representations.{0} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
  (hp : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local instance rightSurvivalTypeFinite : FiniteDimensional ℂ (OT).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance rightSurvivalQuotientGroup : AddCommGroup (QT) := Submodule.Quotient.addCommGroup _
local instance rightSurvivalCoefficientGroup : AddCommGroup (U) := TensorProduct.addCommGroup
local instance rightSurvivalQuotientCoaction : TauCeti.Comodule ℂ B (QT) :=
  Q.compactOppositeNilradicalCoinvariantCoaction hC hB (OT)
local instance rightSurvivalCoefficientCoaction : TauCeti.Comodule ℂ B (U) :=
  Q.compactOppositeDeterminantLeviCoaction hC hB Z
local notation "M" => TauCeti.Comodule.Hom ℂ B (QT) (U)
local instance rightSurvivalHomGroup : AddCommGroup (M) := Module.addCommMonoidToAddCommGroup ℂ
local notation "ev" => evaluation (A := B) («U» := (QT)) (V := (U))
local notation "lift" => Q.compactBottomLayerLeviTensorLift D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hp
local notation "rLift" => Q.rightBottomLayerLeviTensorLift D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hp
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "bD" => Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB ℓB
  (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
  (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)

set_option maxHeartbeats 1500000 in
omit pO in
/-- On the compact bottom layer the signed pairing vanishes whenever
its second vector is killed by the derived parabolic comparison. -/
theorem compactBottomLayerSignedDerivedForm_eq_zero_of_rightBottomLayer_eq_zero
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (HA : (I).InvariantHermitianForm γQ)
    (hc : ∀ (v : Z.V) (x : (I).V),
      HA.toForm (gI v) x = bZ.toForm v (Q.comparisonCounit (Q.normalizedLevi Z) x))
    (E₀ : BK ≅ RK)
    (hE₀ : Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀)
    (E : BP ≅ RP)
    (hE : ∀ Y : Representations.{0} Q.ambientPair,
      (ResK).map (E.hom.app Y) =
        (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ)).hom.app Y)
    (x y : ((BK).obj (UM)).V)
    (hx : linearMap (bottom) (linearMap (E₀.hom.app (UM)) x) = 0) :
    Q.compactBottomLayerSignedDerivedForm D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Z hreal HA E₀ y x = 0 := by
  let i : (UM) ⟶ (ResM).obj I := ofMap (Q.oppositeInducedCompactSubmodule hC Z).inclusion
    (Q.oppositeInducedCompactSubmodule hC Z).inclusion_intertwines
  let m := (BK).map i ≫ ((bD) Q.degree).inv.app I
  let a := E.hom.app I ≫ (RP).map (Q.normalizedOppositeToCoinduced Z)
  let W := (BP).obj I
  let fL := FP E δP (HA.toDualMorphism hB Q.ambient_preservesBracket)
  let compForm := Q.compactBottomLayerSignedDerivedForm D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z hreal HA E₀
  let sgn : ℂ := ((hermitianCohomologySign Q.degree : ℤ) : ℂ)
  obtain ⟨J, hJ⟩ := Q.normalizedLeftDerivedFormMap_factor_of_counit hreal hC hB Z
    Q.degree bZ HA hc W (E.app I) ((δP).app (op I))
  let g := (Q.rightCohomologicalInductionFunctor Q.degree).map
    (bZ.toDualMorphism hB Q.levi_preservesBracket)
  have hfactor : fL ≫ J.hom = a ≫ g := hJ
  have hzero (x : W.V) (hx : linearMap a x = 0) : linearMap fL x = 0 := by
    apply injective_of_mono J.hom
    have h : linearMap J.hom (linearMap fL x) = linearMap g (linearMap a x) :=
      LinearMap.congr_fun (congrArg linearMap hfactor) x
    simpa only [hx, map_zero] using h
  have hI := Q.rightBottomLayerMap_eq_ambientTransport D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z φ E₀ hE₀ E hE
  have ha : linearMap (bottom) (linearMap (E₀.hom.app (UM)) x) =
      linearMap a (linearMap m x) :=
    LinearMap.congr_fun (congrArg linearMap hI) x
  have hcomp := Q.compactMiddleComparison_compatible D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ φ E₀ hE₀ E hE I
  have hraw (x y : ((BK).obj (UM)).V) :
      compForm y x = sgn • restrictedHermitianEvaluation W γP hC P.preservesBracket
        (linearMap fL (linearMap m x)) (linearMap m y) := by
    have h₁ := Q.compactBottomLayerSignedDerivedForm_eq_raw D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Z hreal E₀ HA y x
    have h₂ := Q.derivedHermitianInductionPairing_bottomLayer D hD hDfin S hS hSfin
      hC hB hreal ℓA
      (CompactHecke.integralAtTrivial_left D hD i₀ h₀)
      (CompactHecke.integralAtTrivial_one D hD i₀ h₀) ℓB
      (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
      (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)
      Z E E₀ HA hcomp x y
    exact h₁.trans (congrArg (fun c : ℂ ↦ sgn • c) h₂)
  have hz : linearMap a (linearMap m x) = 0 := ha.symm.trans hx
  have hvanish : restrictedHermitianEvaluation W γP hC P.preservesBracket
      (linearMap fL (linearMap m x)) (linearMap m y) = 0 :=
    (congrArg (fun z ↦ restrictedHermitianEvaluation W γP hC P.preservesBracket z (linearMap m y))
      (hzero (linearMap m x) hz)).trans (by simp only [map_zero, LinearMap.zero_apply])
  exact (hraw x y).trans
    ((congrArg (fun c : ℂ ↦ sgn • c) hvanish).trans (smul_zero _))

set_option maxHeartbeats 1800000 in
/-- For a nondegenerate inducing form, the canonical comparison
is injective on the lifted bottom-layer Levi tensor. This holds even if
the kernel of the middle-degree comparison is nonzero. -/
theorem rightBottomLayerLeviTensorLift_injective_of_counit
    (hZ : bZ.toForm.Nondegenerate)
    (hconn : ∀ a : ℂ ⊗[ℝ] A₀, a * a = a → a = 0 ∨ a = 1)
    (hT : T.IsIrreducible)
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (HA : (I).InvariantHermitianForm γQ)
    (hc : ∀ (v : Z.V) (x : (I).V),
      HA.toForm (gI v) x = bZ.toForm v (Q.comparisonCounit (Q.normalizedLevi Z) x))
    (E₀ : BK ≅ RK)
    (hE₀ : Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀)
    (E : BP ≅ RP)
    (hE : ∀ Y : Representations.{0} Q.ambientPair,
      (ResK).map (E.hom.app Y) =
        (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ)).hom.app Y) :
    Function.Injective (rLift E₀) := by
  have hbase (v w : Z.V) : HA.toForm (gI v) (gI w) = bZ.toForm v w :=
    (hc v (gI w)).trans (congrArg (bZ.toForm v) (Q.comparisonCounit_generator (Q.normalizedLevi Z) w))
  have htensor := Q.quotientLeviBottomLayerPairing_of_normalizedRestriction D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA hbase E₀ hE₀ hT bT
    (nondegenerate_of_diagonal_positive bT.toForm hp) hp
  let b := Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ
  have hb : ((b.comp (ev)).compl₂ (ev)).Nondegenerate :=
    Q.compactBottomLayerCoefficientTensor_nondegenerate S hS hC hB j₀ hj₀ Z T hreal φ bZ bT hp hconn hT hZ
  have hsimple := Q.compactType_nilradicalCoinvariants_simple_of_connected hC hB T hconn hT hreal bT hp
  let : Nontrivial (QT) := hsimple.1
  let : Nontrivial T.V := hT.1
  let r : ℂ := (Module.finrank ℂ (QT) : ℂ) / (Module.finrank ℂ T.V : ℂ)
  have hr : r ≠ 0 := div_ne_zero
    (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) («M» := (QT))).ne')
    (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) («M» := T.V)).ne')
  apply (injective_iff_map_eq_zero (rLift E₀)).mpr
  intro x hx
  apply hb.2 x
  intro y
  have hl := Q.compactBottomLayerSignedDerivedForm_eq_zero_of_rightBottomLayer_eq_zero
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ φ HA hc E₀ hE₀ E hE
    ((lift) x) ((lift) y) hx
  have hand := Q.compactBottomLayer_pairing_on_leviTensor D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA bT hp E₀ hconn hT htensor y x
  have huv : r * b ((ev) y) ((ev) x) = 0 := hand.symm.trans hl
  exact (mul_eq_zero.mp huv).resolve_left hr

end ClassicalFPP.ProperThetaStableParabolic
