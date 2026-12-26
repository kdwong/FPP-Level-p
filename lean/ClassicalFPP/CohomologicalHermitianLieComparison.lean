import ClassicalFPP.HermitianInductionCompactRestriction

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

set_option maxHeartbeats 800000 in
/-- The derived ambient Hermitian comparison followed by compact restriction. -/
def derivedHermitianAmbientRestriction
    (X : GKModule.{u} Q.ambientPair) (n : ℕ) :
    (ResK).obj ((HP).obj (op (((BPD) n).obj X))) ⟶
      ((ZKD) n).obj ((HM).obj (op ((ResM).obj X))) := by
  let a : (ResK).obj ((HP).obj (op (((BPD) n).obj X))) ⟶
      (ResK).obj (((ZPD) n).obj ((HQ).obj (op X))) :=
    (ResK).map (((dP) n).hom.app (op X))
  let b : (ResK).obj (((ZPD) n).obj ((HQ).obj (op X))) ⟶
      ((ZKD) n).obj ((ResM).obj ((HQ).obj (op X))) :=
    ((zD) n).hom.app ((HQ).obj (op X))
  let c : ((ZKD) n).obj ((ResM).obj ((HQ).obj (op X))) ⟶
      ((ZKD) n).obj ((HM).obj (op ((ResM).obj X))) :=
    ((ZKD) n).map ((eQ).hom.app (op X))
  exact (a ≫ b) ≫ c

set_option maxHeartbeats 800000 in
/-- The compact derived Hermitian comparison after the Bernstein restriction isomorphism. -/
def derivedHermitianCompactRestriction
    (X : GKModule.{u} Q.ambientPair) (n : ℕ) :
    (ResK).obj ((HP).obj (op (((BPD) n).obj X))) ⟶
      ((ZKD) n).obj ((HM).obj (op ((ResM).obj X))) := by
  let a : (ResK).obj ((HP).obj (op (((BPD) n).obj X))) ⟶
      (HK).obj (op ((ResK).obj (((BPD) n).obj X))) :=
    (eP).hom.app (op (((BPD) n).obj X))
  let b : (HK).obj (op ((ResK).obj (((BPD) n).obj X))) ⟶
      (HK).obj (op (((BKD) n).obj ((ResM).obj X))) :=
    (HK).map (((bD) n).inv.app X).op
  let c : (HK).obj (op (((BKD) n).obj ((ResM).obj X))) ⟶
      ((ZKD) n).obj ((HM).obj (op ((ResM).obj X))) :=
    ((dK) n).hom.app (op ((ResM).obj X))
  exact (a ≫ b) ≫ c

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical Hermitian comparison of the derived induction functors
commutes with restriction to the compact Lie algebra. -/
theorem derivedHermitianInductionComparison_compactLie
    (X : GKModule.{u} Q.ambientPair) (n : ℕ) :
    Q.derivedHermitianAmbientRestriction D hD hDfin S hS hSfin hC hB hreal
        l hl h₁ lB hlB h₁B X n =
      Q.derivedHermitianCompactRestriction D hD hDfin S hS hSfin hC hB hreal
        l hl h₁ lB hlB h₁B X n := by
  dsimp only [derivedHermitianAmbientRestriction, derivedHermitianCompactRestriction]
  conv_lhs => rw [Category.assoc]
  conv_rhs => rw [Category.assoc]
  letI : (ResM).PreservesProjectiveObjects :=
    Q.restrictLeviToCompactLie_preservesProjectiveObjects hC hB lB hlB h₁B
  let J : ProjectiveResolution X := ProjectiveResolution.of X
  clear_value J
  let J₀ : ProjectiveResolution ((ResM).obj X) := (ResM).mapProjectiveResolution J
  let X₀ := (ResM).obj X
  let I : CategoryTheory.InjectiveResolution ((HQ).obj (op X)) :=
    restrictedHermitianDual_injectiveResolution (γQ) hB (hQ) lB hlB h₁B X J
  let I₀ : CategoryTheory.InjectiveResolution ((HM).obj (op X₀)) :=
    restrictedHermitianDual_injectiveResolution (γM) hB (hM) lB hlB h₁B X₀ J₀
  let I' : CategoryTheory.InjectiveResolution ((ResM).obj ((HQ).obj (op X))) :=
    RightDerived.mapInjectiveResolution (ResM) I
  let U : ChainComplex (GKModule.{u} P.pairCoordinates) ℕ :=
    ((BP).mapHomologicalComplex (down)).obj J.complex
  let U₀ : ChainComplex (GKModule.{u} (KPair)) ℕ :=
    ((BK).mapHomologicalComplex (down)).obj J₀.complex
  let W : CochainComplex (GKModule.{u} P.pairCoordinates) ℕ :=
    ((ΓP).mapHomologicalComplex (up)).obj I.cocomplex
  let W₀ : CochainComplex (GKModule.{u} (KPair)) ℕ := (ZKc).obj I₀.cocomplex
  let a : ((BPD) n).obj X ≅ U.homology n := J.isoLeftDerivedObj (BP) n
  let a₀ : ((BKD) n).obj X₀ ≅ U₀.homology n := J₀.isoLeftDerivedObj (BK) n
  let c : ((ZPD) n).obj ((HQ).obj (op X)) ≅ W.homology n := I.isoRightDerivedObj (ΓP) n
  let c₀ : ((ZKD) n).obj ((HM).obj (op X₀)) ≅ W₀.homology n := I₀.isoRightDerivedObj (ΓK) n
  let c' : ((ZKD) n).obj ((ResM).obj ((HQ).obj (op X))) ≅
      ((ZKc).obj I'.cocomplex).homology n := I'.isoRightDerivedObj (ΓK) n
  let bC : ((ResK).mapHomologicalComplex (down)).obj U ≅ U₀ :=
    (Functor.mapHomologicalComplexCompIso (eB) (down)).app J.complex
  let zC : (ResKc).obj W ⟶
      (ZKc).obj (((ResM).mapHomologicalComplex (up)).obj I.cocomplex) :=
    (Functor.mapHomologicalComplexCompIso (eZ) (up)).hom.app I.cocomplex
  let q : ((ResM).mapHomologicalComplex (up)).obj I.cocomplex ⟶ I₀.cocomplex :=
    (Functor.mapHomologicalComplexCompIso (eQ) (up)).hom.app J.complex.op
  let b : (ResK).obj (U.homology n) ≅ U₀.homology n :=
    ((U.sc n).mapHomologyIso (ResK)).symm ≪≫ HomologicalComplex.homologyMapIso bC n
  let η : ((HP).mapHomologicalComplex (up)).obj U.op ⟶ W := by
    dsimp only [W, I, restrictedHermitianDual_injectiveResolution]
    exact (NatIso.mapHomologicalComplex (δP) (up)).hom.app J.complex.op
  let η₀ : (HKc).obj U₀.op ⟶ W₀ := by
    dsimp only [W₀, I₀, restrictedHermitianDual_injectiveResolution]
    exact (NatIso.mapHomologicalComplex (δK) (up)).hom.app J₀.complex.op
  let f : (HP).obj (op (U.homology n)) ⟶ W.homology n := (UC U n).hom ≫ Hmap η n
  let f₀ : (HK).obj (op (U₀.homology n)) ⟶ W₀.homology n := (UK U₀ n).hom ≫ Hmap η₀ n
  let g : (ResK).obj (W.homology n) ⟶ W₀.homology n :=
    ((W.sc n).mapHomologyIso (ResK)).inv ≫ Hmap zC n ≫ Hmap ((ZKc).map q) n
  have h : (ResK).map f ≫ g =
      (eP).hom.app (op (U.homology n)) ≫ (HK).map b.inv.op ≫ f₀ := by
    have hH := Q.hermitianInductionComparison_compactLie_homology D hD hDfin S hS hSfin
      hC hB hreal l hl h₁ J.complex n
    change (ResK).map f ≫ ((W.sc n).mapHomologyIso (ResK)).inv ≫ Hmap (zC ≫ (ZKc).map q) n =
      (eP).hom.app (op (U.homology n)) ≫
        (HK).map (((U.sc n).mapHomologyIso (ResK)).hom).op ≫ (HK).map (Hmap bC.inv n).op ≫
        (UK U₀ n).hom ≫ Hmap η₀ n at hH
    rw [HomologicalComplex.homologyMap_comp] at hH
    change (ResK).map f ≫ g = (eP).hom.app (op (U.homology n)) ≫
      (HK).map (Hmap bC.inv n ≫ ((U.sc n).mapHomologyIso (ResK)).hom).op ≫ f₀
    rw [op_comp, (HK).map_comp, Category.assoc]
    exact hH
  have hb : ((bD) n).app X = (ResK).mapIso a ≪≫ b ≪≫ a₀.symm := by
    apply Iso.ext
    unfold bernsteinDerived_compactLieIso PairHecke.bernsteinDerivedLieRestrictionIso
    exact LeftDerived.projectionIso_hom_app_eq (BP) (ResK) (ResM) (eB) n J
  have hz : ((zD) n).hom.app ((HQ).obj (op X)) =
      (ResK).map c.hom ≫ ((W.sc n).mapHomologyIso (ResK)).inv ≫ Hmap zC n ≫ c'.inv := by
    unfold zuckermanDerived_compactLieIso RationalInduction.zuckermanDerivedLieRestrictionIso
    exact RightDerived.projectionIso_hom_app_eq (eZ) I n
  have hq₀ : I'.ι.f 0 ≫ q.f 0 = (eQ).hom.app (op X) ≫ I₀.ι.f 0 :=
    restrictedHermitianDual_injectiveResolution_restrict_ι_zero (γQ) hB (hQ) lB hlB h₁B
      (γM) (hM) (ResM) (eQ) X J
  have hz₀ : c'.inv ≫ ((ZKD) n).map ((eQ).hom.app (op X)) = Hmap ((ZKc).map q) n ≫ c₀.inv :=
    InjectiveResolution.isoRightDerivedObj_inv_naturality ((eQ).hom.app (op X)) I' I₀ q hq₀ (ΓK) n
  have hright : ((zD) n).hom.app ((HQ).obj (op X)) ≫ ((ZKD) n).map ((eQ).hom.app (op X)) =
      (ResK).map c.hom ≫ g ≫ c₀.inv := by
    rw [hz]
    simp only [g, Category.assoc]
    rw [hz₀]
  have hpD : ((dP) n).hom.app (op X) = (HP).map a.inv.op ≫ f ≫ c.inv := by
    rw [derivedHermitianComparisonNatIso_hom_app_resolution D hD hDfin S hS hSfin
      (r) (hP) (hQ) (γP) hC (γQ) hB l hl h₁ lB hlB h₁B (δP) X J n]
    change ((HP).map a.inv.op ≫ (UC U n).hom) ≫ _ ≫ c.inv = _
    simp only [f, η, id, HomologicalComplex.homologyMapIso_hom, Iso.app_hom, Category.assoc]
  have hkD : ((dK) n).hom.app (op X₀) = (HK).map a₀.inv.op ≫ f₀ ≫ c₀.inv := by
    rw [derivedHermitianComparisonNatIso_hom_app_resolution D hD hDfin S hS hSfin
      (s) (hK) (hM) (γK) hC (γM) hB l hl h₁ lB hlB h₁B (δK) X₀ J₀ n]
    change ((HK).map a₀.inv.op ≫ (UK U₀ n).hom) ≫ _ ≫ c₀.inv = _
    simp only [f₀, η₀, id, HomologicalComplex.homologyMapIso_hom, Iso.app_hom, Category.assoc]
  rw [hpD, hright, hkD]
  have hb' : ((bD) n).inv.app X = ((ResK).mapIso a ≪≫ b ≪≫ a₀.symm).inv :=
    congrArg Iso.inv hb
  rw [hb']
  exact HomologyComparison.dual_comparison_transport (ResK) (HP) (HK) (eP) a a₀ b c c₀ f f₀ g h

end Derived

end Homology

end ClassicalFPP.ProperThetaStableParabolic
