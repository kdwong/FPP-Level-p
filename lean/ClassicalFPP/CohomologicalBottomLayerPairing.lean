import ClassicalFPP.CohomologicalHermitianLieComparison
import ClassicalFPP.PairHermitianFunctorEvaluation
import ClassicalFPP.HermitianCohomologySign

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.PairHecke ClassicalFPP.GKModule
open ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

set_option allowUnsafeReducibility true in
attribute [local reducible] GKModule.inflate GKModule.restrictCompact GKModule.restrictCompactFunctor

attribute [local irreducible] bernsteinLieRestrictionIso zuckermanLieRestrictionIso
  hermitianInductionComparison completedRestrictionDualIso restrictedHermitianDual_restrictLieNatIso

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun j ↦ (S j).toSubmodule))
  (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (hreal : P.AdjointDefinedOverReal)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "KPair" => P.compactLiePair hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "r" => Q.compactPairRestriction
local notation "s" => Q.compactLiePairRestriction hC
local notation "hP" => P.preservesBracket
local notation "hQ" => Q.ambient_preservesBracket
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hp" => P.compactLiePair_adjoint hC
local notation "hq" => Q.compactLieAtLeviGroup_adjoint hC
local notation "ip" => P.compactLiePair_inclusion hC
local notation "iq" => Q.compactLieAtLeviGroup_inclusion hC
local notation "dp" => P.adjoint_differential
local notation "dq" => Q.ambient_adjoint_differential
local notation "γP" => P.pairCoordinatesConjugation hreal
local notation "γQ" => Q.ambientPairConjugation hreal
local notation "γK" => P.compactLiePairConjugation hC hreal
local notation "γM" => Q.compactLieAtLeviGroupConjugation hC hreal
local notation "ResK" => restrictLieFunctor P.k.incl (ip) (hp)
local notation "ResM" => restrictLieFunctor P.k.incl (iq) (hq)
local notation "HP" => restrictedHermitianDualFunctor (γP) hC (hP)
local notation "HQ" => restrictedHermitianDualFunctor (γQ) hB (hQ)
local notation "HK" => restrictedHermitianDualFunctor (γK) hC (hK)
local notation "HM" => restrictedHermitianDualFunctor (γM) hB (hM)
local notation "BP" => bernsteinFunctor D hD hDfin S hS hSfin (r) (hP) (hQ)
local notation "BK" => bernsteinFunctor D hD hDfin S hS hSfin (s) (hK) (hM)
local notation "zP" => restrictCompactZuckermanAdjunction (r) (hP)
local notation "zK" => restrictCompactZuckermanAdjunction (s) (hK)
local notation "ΓK" => zuckermanFunctor (Q := MPair) (hK) Q.restriction.toCoalgHom.toLinearMap
local notation "hcoord" => fun a ↦ Eq.symm (Q.compactLeviCoordinateConjugation_apply hreal a)

local notation "δP" => hermitianInductionComparison (r) (hP) (hQ) (γP) hC (γQ) hB
  (fun _ ↦ rfl) (hcoord)
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin (r) (hP) (hQ))
  (completedRestrictionDualIso D hD hDfin S hS hSfin (r) (hP) (hQ) hC hB)
local notation "δK" => hermitianInductionComparison (s) (hK) (hM) (γK) hC (γM) hB
  (fun _ ↦ rfl) (hcoord)
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin (s) (hK) (hM))
  (completedRestrictionDualIso D hD hDfin S hS hSfin (s) (hK) (hM) hC hB)
local notation "eP" => restrictedHermitianDual_restrictLieNatIso (γP) P.k.incl
  Subtype.val_injective (ip) (hp) P.compactLieConjugation (fun _ ↦ rfl) hC (hP) (hK)
local notation "eQ" => restrictedHermitianDual_restrictLieNatIso (γQ) P.k.incl
  Subtype.val_injective (iq) (hq) P.compactLieConjugation (fun _ ↦ rfl) hB (hQ) (hM)
local notation "eZ" => zuckermanLieRestrictionIso P.k (r) (s) rfl hB
  (hP) (hQ) (hp) (hq) (ip) (iq) (dp) (dq) (hK)
local notation "hconj" => P.pairCoordinates.inclusion_conjugateTangent (hP) (dp)
  (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤))
local notation "eB" => bernsteinLieRestrictionIso D hD hDfin S hS hSfin P.k (s)
  (hP) (hK) (hM) (hp) (hq) (ip) (iq) hC (dp) (hconj) (r) (hQ) rfl

local notation "up" => ComplexShape.up ℕ
local notation "down" => ComplexShape.down ℕ

section Homology

variable (l : WithConv ((ℂ ⊗[ℝ] A₀) →ₗ[ℂ] ℂ))
  (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : ℂ ⊗[ℝ] A₀) = 1)

local instance : (ResK).PreservesHomology :=
  restrictLie_preservesHomology P.k P.pairCoordinates (KPair) (hP) (hp) (ip) (dp)

local notation "ΓP" => zuckermanFunctor (Q := Q.ambientPair) (hP)
  Q.restriction.toCoalgHom.toLinearMap
local notation "ResKc" => Functor.mapHomologicalComplex (ResK) (up)
local notation "ZKc" => Functor.mapHomologicalComplex (ΓK) (up)
local notation "HKc" => Functor.mapHomologicalComplex (HK) (up)
local notation "O" => HomologicalComplex.opFunctor (GKModule (KPair)) (down)
local notation "UC" => restrictedHermitianDual_homologyIso (γP) hC (hP) l hl h₁
local notation "UK" => restrictedHermitianDual_homologyIso (γK) hC (hK) l hl h₁
local notation "Hmap" => HomologicalComplex.homologyMap

section Derived

variable (lB : WithConv (B →ₗ[ℂ] ℂ))
  (hlB : CompactHecke.IsLeftIntegral lB) (h₁B : lB (1 : B) = 1)

variable [EnoughProjectives (GKModule.{u} Q.ambientPair)]
  [EnoughProjectives (GKModule.{u} (Q.compactLieAtLeviGroup hC))]
local instance : EnoughInjectives (GKModule.{u} Q.ambientPair) := GKModule.enoughInjectives (hQ)
local instance : EnoughInjectives (GKModule.{u} (MPair)) := GKModule.enoughInjectives (hM)
local instance : (ResM).PreservesHomology :=
  restrictLie_preservesHomology P.k Q.ambientPair (MPair) (hQ) (hq) (iq) (dq)
local instance : (ResM).PreservesInjectiveObjects :=
  restrictLie_preservesInjectiveObjects P.k Q.ambientPair (MPair) (hQ) (hq) (iq) (dq)

local notation "dP" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin
  (r) (hP) (hQ) (γP) hC (γQ) hB l hl h₁ lB hlB h₁B (δP)
local notation "dK" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin
  (s) (hK) (hM) (γK) hC (γM) hB l hl h₁ lB hlB h₁B (δK)
local notation "bD" => Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB lB hlB h₁B
local notation "zD" => Q.zuckermanDerived_compactLieIso hC hB
local notation "BPD" => bernsteinDerived D hD hDfin S hS hSfin (r) (hP) (hQ)
local notation "BKD" => bernsteinDerived D hD hDfin S hS hSfin (s) (hK) (hM)
local notation "ZPD" => zuckermanDerived (hP) (hQ) Q.restriction.toCoalgHom.toLinearMap
local notation "ZKD" => zuckermanDerived (hK) (hM) Q.restriction.toCoalgHom.toLinearMap

attribute [local irreducible] derivedHermitianComparisonNatIso
  bernsteinDerived_compactLieIso zuckermanDerived_compactLieIso

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- With compatible Bernstein–Zuckerman comparisons, the pairing induced from
the ambient coefficient agrees with the compact pairing after restriction. -/
theorem derivedHermitianInductionFormMap_compactLie
    (X : GKModule.{u} Q.ambientPair) (n : ℕ)
    (E : (BPD) n ≅ (ZPD) n) (E₀ : (BKD) n ≅ (ZKD) n)
    (hE : (ResK).map (E.hom.app X) ≫ ((zD) n).hom.app X =
      ((bD) n).hom.app X ≫ E₀.hom.app ((ResM).obj X))
    (f : X ⟶ (HQ).obj (op X)) :
    ((bD) n).inv.app X ≫ (ResK).map
      (bernsteinDerivedFormMap D hD hDfin S hS hSfin (r) (hP) (hQ)
        (γP) hC (γQ) hB E ((dP) n) f) ≫
      (eP).hom.app (op (((BPD) n).obj X)) ≫ (HK).map (((bD) n).inv.app X).op =
    bernsteinDerivedFormMap D hD hDfin S hS hSfin (s) (hK) (hM)
      (γK) hC (γM) hB E₀ ((dK) n) ((ResM).map f ≫ (eQ).hom.app (op X)) := by
  let b := ((bD) n).app X
  let z := ((zD) n).hom.app X
  let g := ((zD) n).hom.app ((HQ).obj (op X)) ≫ ((ZKD) n).map ((eQ).hom.app (op X))
  let t := (eP).hom.app (op (((BPD) n).obj X)) ≫ (HK).map b.inv.op
  have hf : (ResK).map (((ZPD) n).map f) ≫ g =
      z ≫ ((ZKD) n).map ((ResM).map f ≫ (eQ).hom.app (op X)) := by
    have hn : (ResK).map (((ZPD) n).map f) ≫ ((zD) n).hom.app ((HQ).obj (op X)) =
        z ≫ ((ZKD) n).map ((ResM).map f) := ((zD) n).hom.naturality f
    have h := congrArg (· ≫ ((ZKD) n).map ((eQ).hom.app (op X))) hn
    simpa only [g, Category.assoc, ((ZKD) n).map_comp] using h
  have hd : (ResK).map (((dP) n).hom.app (op X)) ≫ g =
      t ≫ ((dK) n).hom.app (op ((ResM).obj X)) := by
    have h := Q.derivedHermitianInductionComparison_compactLie D hD hDfin S hS hSfin
      hC hB hreal l hl h₁ lB hlB h₁B X n
    dsimp only [derivedHermitianAmbientRestriction, derivedHermitianCompactRestriction] at h
    exact (Category.assoc _ _ _).symm.trans h
  have h := HomologyComparison.induced_pairing_transport (ResK) b z g t (E.hom.app X)
    (((ZPD) n).map f) (((dP) n).app (op X)) (E₀.hom.app ((ResM).obj X))
    (((ZKD) n).map ((ResM).map f ≫ (eQ).hom.app (op X))) (((dK) n).app (op ((ResM).obj X)))
    hE hf hd
  simpa only [bernsteinDerivedFormMap, compactPairRestriction, compactLiePairRestriction,
    Iso.app_inv, b, t, Category.assoc] using h

local notation "FP" => bernsteinDerivedFormMap D hD hDfin S hS hSfin
  (r) (hP) (hQ) (γP) hC (γQ) hB
local notation "FK" => bernsteinDerivedFormMap D hD hDfin S hS hSfin
  (s) (hK) (hM) (γK) hC (γM) hB

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the middle derived compact bottom layer, the pairing induced from the
compact coefficient equals the pullback of the restricted ambient pairing. -/
theorem derivedHermitianInductionFormMap_bottomLayer
    (Z : GKModule.{u} Q.leviPair)
    (E : (BPD) Q.degree ≅ (ZPD) Q.degree)
    (E₀ : (BKD) Q.degree ≅ (ZKD) Q.degree) :
    let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
    ∀ (H : I.InvariantHermitianForm (γQ))
      (hE : (ResK).map (E.hom.app I) ≫ ((zD) Q.degree).hom.app I =
        ((bD) Q.degree).hom.app I ≫ E₀.hom.app ((ResM).obj I)),
    let U := Q.oppositeInducedCompactSubmodule hC Z
    let i : U.asGKModule ⟶ (ResM).obj I := ofMap U.inclusion U.inclusion_intertwines
    let m := ((BKD) Q.degree).map i ≫ ((bD) Q.degree).inv.app I
    let f := H.toDualMorphism hB (hQ)
    let f₀ := (Q.oppositeInducedCompactHermitianForm hC Z hreal H).toDualMorphism hB (hM)
    (FK) E₀ ((dK) Q.degree) f₀ =
      m ≫ (ResK).map ((FP) E ((dP) Q.degree) f) ≫
        (eP).hom.app (op (((BPD) Q.degree).obj I)) ≫ (HK).map m.op := by
  intro I₀ H hE U₀ i m f f₀
  let f' := (ResM).map f ≫ (eQ).hom.app (op I₀)
  have hU : f₀ = i ≫ f' ≫ (HM).map i.op := by
    have h := Q.oppositeInducedCompactHermitianForm_toDualMorphism hC Z hreal hB H
    simpa only [f', Category.assoc] using h
  have hPullback := bernsteinDerivedFormMap_pullback D hD hDfin S hS hSfin (s) (hK) (hM)
    (γK) hC (γM) hB E₀ ((dK) Q.degree) i f'
  have hr := Q.derivedHermitianInductionFormMap_compactLie D hD hDfin S hS hSfin
    hC hB hreal l hl h₁ lB hlB h₁B I₀ Q.degree E E₀ hE f
  calc
    _ = (FK) E₀ ((dK) Q.degree) (i ≫ f' ≫ (HM).map i.op) :=
      congrArg ((FK) E₀ ((dK) Q.degree)) hU
    _ = ((BKD) Q.degree).map i ≫ (FK) E₀ ((dK) Q.degree) f' ≫
        (HK).map (((BKD) Q.degree).map i).op := hPullback.symm
    _ = _ := by
      rw [← hr]
      simp only [m, op_comp, (HK).map_comp, Category.assoc]

include l hl h₁ lB hlB h₁B in
/-- The compact middle-degree form is the pullback of the ambient derived
form on the actual bottom-layer vectors. -/
theorem derivedHermitianInductionPairing_bottomLayer
    (Z : GKModule.{u} Q.leviPair)
    (E : (BPD) Q.degree ≅ (ZPD) Q.degree)
    (E₀ : (BKD) Q.degree ≅ (ZKD) Q.degree)
    (H : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm (γQ))
    (hE : (ResK).map (E.hom.app (Q.oppositeInducedPair (Q.normalizedLevi Z))) ≫
        ((zD) Q.degree).hom.app (Q.oppositeInducedPair (Q.normalizedLevi Z)) =
      ((bD) Q.degree).hom.app (Q.oppositeInducedPair (Q.normalizedLevi Z)) ≫
        E₀.hom.app ((ResM).obj (Q.oppositeInducedPair (Q.normalizedLevi Z)))) :
    let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
    let U := Q.oppositeInducedCompactSubmodule hC Z
    let i : U.asGKModule ⟶ (ResM).obj I := ofMap U.inclusion U.inclusion_intertwines
    let m := ((BKD) Q.degree).map i ≫ ((bD) Q.degree).inv.app I
    let f := H.toDualMorphism hB (hQ)
    let f₀ := (Q.oppositeInducedCompactHermitianForm hC Z hreal H).toDualMorphism hB (hM)
    ∀ v w : (((BKD) Q.degree).obj U.asGKModule).V,
      restrictedHermitianFunctorEvaluation (((BKD) Q.degree).obj U.asGKModule)
          γK hC hK (linearMap ((FK) E₀ ((dK) Q.degree) f₀) v) w =
        restrictedHermitianFunctorEvaluation (((BPD) Q.degree).obj I)
          γP hC hP (linearMap ((FP) E ((dP) Q.degree) f) (linearMap m v))
            (linearMap m w) := by
  intro I U i m f f₀ v w
  have h := Q.derivedHermitianInductionFormMap_bottomLayer D hD hDfin S hS hSfin
    hC hB hreal l hl h₁ lB hlB h₁B Z E E₀ H hE
  have hv := congrArg (fun t ↦ linearMap t v) h
  simp only [linearMap_comp, LinearMap.comp_apply] at hv
  rw [hv]
  let V₀ := ((BPD) Q.degree).obj I
  let W₀ := ((BKD) Q.degree).obj U.asGKModule
  let t := linearMap ((FP) E ((dP) Q.degree) f) (linearMap m v)
  change restrictedHermitianEvaluation W₀ γK hC hK
      (linearMap ((HK).map m.op) (linearMap ((eP).hom.app (op V₀)) t)) w =
    restrictedHermitianEvaluation V₀ γP hC hP t (linearMap m w)
  calc
    _ = restrictedHermitianEvaluation ((ResK).obj V₀) γK hC hK
          (linearMap ((eP).hom.app (op V₀)) t) (linearMap m w) :=
      restrictedHermitianDualFunctor_evaluation γK hC hK m _ w
    _ = _ := restrictedHermitianDual_restrictLieNatIso_evaluation γP P.k.incl
      Subtype.val_injective (ip) (hp) P.compactLieConjugation (fun _ ↦ rfl)
      hC hP hK V₀ t (linearMap m w)

include l hl h₁ lB hlB h₁B in
/-- Positivity of the signed compact derived pairing passes to the image of
the actual bottom-layer map in left cohomological induction. -/
theorem derivedHermitianInductionPairing_positive_on_bottomLayerImage
    (Z : GKModule.{u} Q.leviPair)
    (E : (BPD) Q.degree ≅ (ZPD) Q.degree)
    (E₀ : (BKD) Q.degree ≅ (ZKD) Q.degree)
    (H : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm (γQ))
    (hE : (ResK).map (E.hom.app (Q.oppositeInducedPair (Q.normalizedLevi Z))) ≫
        ((zD) Q.degree).hom.app (Q.oppositeInducedPair (Q.normalizedLevi Z)) =
      ((bD) Q.degree).hom.app (Q.oppositeInducedPair (Q.normalizedLevi Z)) ≫
        E₀.hom.app ((ResM).obj (Q.oppositeInducedPair (Q.normalizedLevi Z)))) :
    let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
    let U := Q.oppositeInducedCompactSubmodule hC Z
    let i : U.asGKModule ⟶ (ResM).obj I := ofMap U.inclusion U.inclusion_intertwines
    let m := ((BKD) Q.degree).map i ≫ ((bD) Q.degree).inv.app I
    let f := H.toDualMorphism hB (hQ)
    let f₀ := (Q.oppositeInducedCompactHermitianForm hC Z hreal H).toDualMorphism hB (hM)
    let sgn : ℂ := ((hermitianCohomologySign Q.degree : ℤ) : ℂ)
    (∀ v : (((BKD) Q.degree).obj U.asGKModule).V, v ≠ 0 →
      0 < (sgn •
        restrictedHermitianFunctorEvaluation (((BKD) Q.degree).obj U.asGKModule)
          γK hC hK (linearMap ((FK) E₀ ((dK) Q.degree) f₀) v) v).re) →
    ∀ y ∈ LinearMap.range (linearMap m), y ≠ 0 →
      0 < (sgn •
        restrictedHermitianFunctorEvaluation (((BPD) Q.degree).obj I)
          γP hC hP (linearMap ((FP) E ((dP) Q.degree) f) y) y).re := by
  intro I U i m f f₀ sgn hpos y hy hne
  obtain ⟨v, rfl⟩ := hy
  have hv : v ≠ 0 := by
    intro hz
    apply hne
    simp [hz]
  have he := Q.derivedHermitianInductionPairing_bottomLayer D hD hDfin S hS hSfin
    hC hB hreal l hl h₁ lB hlB h₁B Z E E₀ H hE v v
  exact (congrArg (fun z : ℂ ↦ (sgn • z).re) he) ▸ hpos v hv

variable (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))

local notation "Wk" => P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)

include i₀ h₀ j₀ hj₀ in
set_option maxHeartbeats 1200000 in
/-- With the same determinant normalization, the compact bottom-layer morphism
to the Hermitian dual is the pullback of the morphism on left cohomological
induction. Invertibility of the parabolic comparison is not assumed. -/
theorem exists_leftBottomLayer_pairing
    (Z : GKModule.{u} Q.leviPair)
    (H : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm (γQ))
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (Wk)) (Wk)) ≃ₗ[ℂ] ℂ) :
    ∃ (E : (BPD) Q.degree ≅ (ZPD) Q.degree) (E₀ : (BKD) Q.degree ≅ (ZKD) Q.degree),
      let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
      let U := Q.oppositeInducedCompactSubmodule hC Z
      let i : U.asGKModule ⟶ (ResM).obj I := ofMap U.inclusion U.inclusion_intertwines
      let m := ((BKD) Q.degree).map i ≫ ((bD) Q.degree).inv.app I
      (FK) E₀ ((dK) Q.degree)
          ((Q.oppositeInducedCompactHermitianForm hC Z hreal H).toDualMorphism hB (hM)) =
        m ≫ (ResK).map ((FP) E ((dP) Q.degree) (H.toDualMorphism hB (hQ))) ≫
          (eP).hom.app (op (((BPD) Q.degree).obj I)) ≫ (HK).map m.op := by
  obtain ⟨E, hE⟩ := Q.exists_bernsteinZuckermanMiddle_ambientNatIso D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε
  obtain ⟨E₀, hE₀⟩ := Q.exists_bernsteinZuckermanMiddle_compactCoefficientNatIso D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε
  refine ⟨E, E₀, ?_⟩
  have hR : (ResK).map (E.hom.app (Q.oppositeInducedPair (Q.normalizedLevi Z))) ≫
      ((zD) Q.degree).hom.app (Q.oppositeInducedPair (Q.normalizedLevi Z)) =
      ((bD) Q.degree).hom.app (Q.oppositeInducedPair (Q.normalizedLevi Z)) ≫
        E₀.hom.app ((ResM).obj (Q.oppositeInducedPair (Q.normalizedLevi Z))) := by
    rw [hE]
    have hlB' : lB = CompactHecke.localUnit S hS {j₀} := by
      simpa only [h₁B, one_smul] using CompactHecke.leftIntegral_eq S hS j₀ hj₀ lB hlB
    simpa only [hlB'] using
      (Q.bernsteinZuckermanMiddle_compactCoefficient_restriction D hD hDfin S hS hSfin
        hC hB i₀ h₀ j₀ hj₀ ε E₀ hE₀ (Q.oppositeInducedPair (Q.normalizedLevi Z))).symm
  exact Q.derivedHermitianInductionFormMap_bottomLayer D hD hDfin S hS hSfin
    hC hB hreal l hl h₁ lB hlB h₁B Z E E₀ H hR

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A fixed determinant-normalized compact comparison admits one ambient
comparison, compatible on every coefficient, which gives the bottom-layer
pullback identity for all inducing modules and invariant Hermitian forms. -/
theorem exists_leftBottomLayer_pairing_of_compactComparison
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (Wk)) (Wk)) ≃ₗ[ℂ] ℂ)
    (E₀ : (BKD) Q.degree ≅ (ZKD) Q.degree)
    (hE₀ : ∀ (V₀ : GKModule.{u} (MPair)) (T : GKModule.{u} (KPair))
      [FiniteDimensional ℂ T.V] (f : T ⟶ ((BKD) Q.degree).obj V₀),
      f ≫ E₀.hom.app V₀ =
        (Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ T V₀ ε).hom f) :
    ∃ E : (BPD) Q.degree ≅ (ZPD) Q.degree,
      (∀ X : GKModule.{u} Q.ambientPair,
        (ResK).map (E.hom.app X) ≫ ((zD) Q.degree).hom.app X =
          ((bD) Q.degree).hom.app X ≫ E₀.hom.app ((ResM).obj X)) ∧
      ∀ (Z : GKModule.{u} Q.leviPair)
        (H : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm (γQ)),
      let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
      let U := Q.oppositeInducedCompactSubmodule hC Z
      let i : U.asGKModule ⟶ (ResM).obj I := ofMap U.inclusion U.inclusion_intertwines
      let m := ((BKD) Q.degree).map i ≫ ((bD) Q.degree).inv.app I
      (FK) E₀ ((dK) Q.degree)
          ((Q.oppositeInducedCompactHermitianForm hC Z hreal H).toDualMorphism hB (hM)) =
        m ≫ (ResK).map ((FP) E ((dP) Q.degree) (H.toDualMorphism hB (hQ))) ≫
          (eP).hom.app (op (((BPD) Q.degree).obj I)) ≫ (HK).map m.op := by
  obtain ⟨E, hE⟩ := Q.exists_bernsteinZuckermanMiddle_ambientNatIso D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε
  have hlB' : lB = CompactHecke.localUnit S hS {j₀} := by
    simpa only [h₁B, one_smul] using CompactHecke.leftIntegral_eq S hS j₀ hj₀ lB hlB
  have hR (X : GKModule.{u} Q.ambientPair) :
      (ResK).map (E.hom.app X) ≫ ((zD) Q.degree).hom.app X =
        ((bD) Q.degree).hom.app X ≫ E₀.hom.app ((ResM).obj X) := by
    rw [hE]
    simpa only [hlB'] using
      (Q.bernsteinZuckermanMiddle_compactCoefficient_restriction D hD hDfin S hS hSfin
        hC hB i₀ h₀ j₀ hj₀ ε E₀ hE₀ X).symm
  refine ⟨E, hR, ?_⟩
  intro Z H
  exact Q.derivedHermitianInductionFormMap_bottomLayer D hD hDfin S hS hSfin
    hC hB hreal l hl h₁ lB hlB h₁B Z E E₀ H (hR _)

end Derived

end Homology

end ClassicalFPP.ProperThetaStableParabolic
